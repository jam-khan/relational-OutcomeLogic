import Kuno.Compiler.Step

/-!
# The word frame in Kraken's byte memory

Distinct live cells must have disjoint byte footprints, including the return
address. This is a condition on concrete addresses after all 64-bit arithmetic.
Only slots, outputs, temporaries and writable array elements can change.
-/

namespace Kuno.Compiler
open Lang Std.ExtHashMap

set_option maxHeartbeats 600000

variable {g : Shape} {m : DataMem} {a x y : W}

theorem written (m : DataMem) (a x : W) : Has (write m a x) a x := by
  let bs := Int.toBytes 8 x.toInt
  have len : bs.length = 8 := Int.toBytes_length _ _
  have eq : (List.range 8).map (fun i => (write m a x).get? (a + num i)) = bs.map some := by
    apply List.ext_getElem
    · simp [len]
    intro i hi hj
    have lt : i < 8 := by simpa using hi
    have h := get?_At_idx bs a i (by omega) (by omega)
    rw [get?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h
    simp only [List.getElem_map, List.getElem_range, write, Mem.storeInt, Mem.storeBytes,
      get?_eq_getElem?, union_eq, getElem?_union]
    rw [show (Int.toBytes 8 x.toInt).At a = bs.At a from rfl, h, Option.some_or]
  unfold Has Mem.loadInt Mem.loadBytes
  rw [eq]
  have ok : (bs.map some).mapM id = some bs := by
    rw [List.mapM_map]
    simpa using List.mapM_pure (m := Option) (f := id) (l := bs)
  rw [ok]
  rfl

def Covers (a b : W) := ∃ i < 8, b = a + num i

theorem untouched {b : W} (h : ¬ Covers a b) : (write m a x)[b]? = m[b]? := by
  have hn : b ∉ (Int.toBytes 8 x.toInt).At a := by
    rw [mem_At_iff, Int.toBytes_length]
    exact h
  simp only [write, Mem.storeInt, Mem.storeBytes, union_eq, getElem?_union,
    getElem?_eq_none hn, Option.none_or]

theorem Has.keep {b : W} (h : Has m b y) (apart : ∀ z, Covers b z → ¬ Covers a z) :
    Has (write m a x) b y := by
  unfold Has Mem.loadInt Mem.loadBytes at *
  have eq : (List.range 8).map (fun i => (write m a x).get? (b + num i)) =
      (List.range 8).map (fun i => m.get? (b + num i)) := by
    apply List.map_congr_left
    intro i hi
    rw [get?_eq_getElem?, get?_eq_getElem?]
    exact untouched (apart _ ⟨i, List.mem_range.mp hi, rfl⟩)
  rwa [eq]

inductive Cell (g : Shape) where
  | slot (x : Slot g)
  | len (a : Buffer g)
  | ptr (a : Buffer g)
  | elt (a : Buffer g) (i : Nat)
  | input (i : Nat)
  | out (i : Nat)
  | tmp (i : Nat)
  | ret

structure Env (g : Shape) where
  entry : MachineData
  ra : Int64
  size : Buffer g → Nat
  base : Buffer g → W
  cap : Nat

def Env.count (e : Env g) := (val e.entry .rdx).toNat

def Env.addr (e : Env g) : Cell g → W
  | .slot x => offset (val e.entry .rdi) x.val
  | .len a => offset (val e.entry .rdi) (lenPos a)
  | .ptr a => offset (val e.entry .rdi) (ptrPos a)
  | .elt a i => index (e.base a) (num i)
  | .input i => index (val e.entry .rsi) (num i)
  | .out i => offset (val e.entry .rdi) (outPos g i)
  | .tmp i => offset (val e.entry .rdi) (tmpPos g i)
  | .ret => val e.entry .rsp

def Env.live (e : Env g) : Cell g → Prop
  | .elt a i => i < e.size a
  | .input i => i < e.count
  | .out i | .tmp i => i < e.cap
  | _ => True

def writable : Cell g → Prop
  | .slot _ | .out _ | .tmp _ => True
  | .elt a _ => g.buffers.get a = .rw
  | _ => False

structure Valid (e : Env g) : Prop where
  fit : ∀ a, e.size a < 2 ^ 64
  separate : ∀ c d, e.live c → e.live d → c ≠ d →
    ∀ z, Covers (e.addr c) z → ¬ Covers (e.addr d) z
  aligned : Kraken.X64.Stack.EntryAligned e.entry
  direction : e.entry.df = false

def Framed (e : Env g) (m : DataMem) :=
  ∀ z, (∀ c, e.live c → writable c → ¬ Covers (e.addr c) z) → m[z]? = e.entry.dmem[z]?

/-- Slots and arrays correspond pointwise. Input words before the current
cursor are protected by `Framed` along with the rest of the caller's memory. -/
structure Image (e : Env g) (s : State 64 g) (m : DataMem) : Prop where
  valid : Valid e
  frame : Framed e m
  space : ∀ c, e.live c → ∃ v, Has m (e.addr c) v
  ret : Has m (e.addr .ret) e.ra.toBitVec
  len : ∀ a, Has m (e.addr (.len a)) (num (e.size a))
  ptr : ∀ a, Has m (e.addr (.ptr a)) (e.base a)
  slot : ∀ i, Has m (e.addr (.slot i)) s.store.slot[i.val]
  size : ∀ a : Buffer g, s.store.mem[a.val].size = e.size a
  data : ∀ a : Buffer g, ∀ i, ∀ v, s.store.mem[a.val][i]? = some v →
    Has m (e.addr (.elt a i)) v
  count : s.cursor + s.tape.length = e.count
  tape : ∀ i, ∀ v, s.tape[i]? = some v → Has m (e.addr (.input (s.cursor+i))) (.ofFin v)

variable {e : Env g} {s : State 64 g} {c d : Cell g}

theorem Valid.other (h : Valid e) (hw : e.live d) (hr : e.live c)
    (diff : c ≠ d) (old : Has m (e.addr c) y) : Has (write m (e.addr d) x) (e.addr c) y :=
  old.keep (h.separate c d hr hw diff)

theorem Image.update (h : Image e s m) {st : Store 64 g} (hw : e.live d) (perm : writable d)
    (slots : ∀ i, Has (write m (e.addr d) x) (e.addr (.slot i)) st.slot[i.val])
    (size : ∀ a : Buffer g, st.mem[a.val].size = e.size a)
    (data : ∀ a : Buffer g, ∀ i, ∀ v, st.mem[a.val][i]? = some v →
      Has (write m (e.addr d) x) (e.addr (.elt a i)) v) :
    Image e { s with store := st } (write m (e.addr d) x) := by
  refine ⟨h.valid, ?_, ?_, ?_, ?_, ?_, slots, size, data, h.count, ?_⟩
  · intro z hz
    exact (untouched (hz d hw perm)).trans (h.frame z hz)
  · intro c hc
    by_cases hd : c = d
    · subst c
      exact ⟨x, written ..⟩
    obtain ⟨v, hv⟩ := h.space c hc
    exact ⟨v, h.valid.other hw hc hd hv⟩
  · exact h.valid.other hw trivial (by rintro rfl; exact perm) h.ret
  · intro a
    exact h.valid.other hw trivial (by rintro rfl; exact perm) (h.len a)
  · intro a
    exact h.valid.other hw trivial (by rintro rfl; exact perm) (h.ptr a)
  · intro i v hv
    have hc := h.count
    have hi := (List.getElem?_eq_some_iff.mp (show s.tape[i]? = some v from hv)).choose
    exact h.valid.other hw (show s.cursor + i < e.count by omega)
      (by rintro rfl; exact perm) (h.tape i v hv)

theorem Image.aux (h : Image e s m) (hw : e.live d)
    (aux : (∃ i, d = .tmp i) ∨ ∃ i, d = .out i) :
    Image e s (write m (e.addr d) x) := by
  apply h.update (st := s.store) hw _ _ h.size
  · intro a i v hv
    have hi := (Array.getElem?_eq_some_iff.mp hv).choose
    rw [h.size] at hi
    exact h.valid.other hw hi (by rcases aux with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp)
      (h.data a i v hv)
  · rcases aux with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> trivial
  · intro i
    exact h.valid.other hw trivial
      (by rcases aux with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp) (h.slot i)

theorem Image.put (h : Image e s m) (i : Slot g) (v : W) :
    Image e { s with store := s.store.put i v } (write m (e.addr (.slot i)) v) := by
  apply h.update (d := .slot i) (st := s.store.put i v) trivial trivial _ h.size
  · intro a j x hx
    have hi := (Array.getElem?_eq_some_iff.mp hx).choose
    change j < s.store.mem[a.val].size at hi
    rw [h.size] at hi
    exact h.valid.other (d := .slot i) (c := .elt a j) trivial hi (by simp) (h.data a j x hx)
  · intro j
    by_cases eq : i = j
    · subst j
      simp only [Store.put, Vector.getElem_set_self]
      exact written ..
    · have ne : i.val ≠ j.val := fun he => eq (Fin.ext he)
      simp only [Store.put, Vector.getElem_set_ne i.isLt j.isLt ne]
      exact h.valid.other (d := .slot i) (c := .slot j) trivial trivial (by simp [Ne.symm eq]) (h.slot j)

def replace (s : State 64 g) (a : Buffer g) (i : Nat) (v : W) : State 64 g :=
  let buf := s.store.mem[a.val].setIfInBounds i v
  { s with store := { s.store with mem := s.store.mem.set a.val buf } }

theorem Image.save (h : Image e s m) {a : Buffer g} {i : Nat} (perm : g.buffers.get a = .rw)
    (bound : i < e.size a) (v : W) :
    Image e (replace s a i v) (write m (e.addr (.elt a i)) v) := by
  refine h.update (d := .elt a i) (st := (replace s a i v).store) bound perm ?_ ?_ ?_
  · intro j
    exact h.valid.other (d := .elt a i) bound trivial (by simp) (h.slot j)
  · intro b
    by_cases eq : a = b
    · subst b
      simp only [replace, Vector.getElem_set_self, Array.size_setIfInBounds, h.size]
    · have ne : a.val ≠ b.val := fun he => eq (Fin.ext he)
      simp only [replace, Vector.getElem_set_ne a.isLt b.isLt ne, h.size]
  · intro b j x hx
    by_cases eq : a = b
    · subst b
      simp only [replace, Vector.getElem_set_self, Array.getElem?_setIfInBounds, h.size,
        bound, ↓reduceIte] at hx
      by_cases he : i = j
      · subst j
        simp only [↓reduceIte, Option.some.injEq] at hx
        subst x
        exact written ..
      · simp only [he, ↓reduceIte] at hx
        have hj := (Array.getElem?_eq_some_iff.mp hx).choose
        rw [h.size] at hj
        exact h.valid.other (d := .elt a i) bound hj (by simp [Ne.symm he]) (h.data a j x hx)
    · have ne : a.val ≠ b.val := fun he => eq (Fin.ext he)
      simp only [replace, Vector.getElem_set_ne a.isLt b.isLt ne] at hx
      have hj := (Array.getElem?_eq_some_iff.mp hx).choose
      rw [h.size] at hj
      exact h.valid.other (d := .elt a i) bound hj (by simp [Ne.symm eq]) (h.data b j x hx)

theorem Image.consume (h : Image e s m) {u : Fin (2 ^ 64)} {us : Tape 64}
    (ht : s.tape = u :: us) :
    Image e { s with cursor := s.cursor+1, tape := us } m := by
  refine { h with count := ?_, tape := ?_ }
  · have hc := h.count
    rw [ht, List.length_cons] at hc
    change s.cursor + 1 + us.length = _
    omega
  · intro i v hv
    have load := h.tape (i+1) v (by rw [ht, List.getElem?_cons_succ]; exact hv)
    rw [show s.cursor + (i+1) = s.cursor + 1 + i by omega] at load
    exact load

/-- Only the listed caller-save registers and the arithmetic flags are scratch.
The predicate deliberately depends on the protected projections alone. -/
def Regs (e : Env g) (cursor : Nat) (s : MachineData) :=
  val s .rdi = val e.entry .rdi ∧ val s .rsi = val e.entry .rsi ∧
  val s .r8 = val e.entry .rdx ∧ val s .r9 = num cursor ∧
  val s .rsp = val e.entry .rsp ∧ s.df = e.entry.df ∧ Kraken.X64.SysV.SavedRegs e.entry s

def Mirrors (slot : Option (Slot g)) (st : State 64 g) (v : W) :=
  ∀ x : Slot g, slot = some x → v = st.store.slot[x.val]

/-- Every allocated register mirrors its slot, including on loop back edges. -/
def Cached (pin : Pins g) (st : State 64 g) (t : MachineData) :=
  Mirrors pin.first st (val t .r11) ∧ Mirrors pin.second st (val t .r10)

def Inv (pin : Pins g) (e : Env g) (st : State 64 g) (s : MachineData) :=
  Regs e st.cursor s ∧ Image e st s.dmem ∧ Cached pin st s

theorem Inv.control {pin : Pins g} {t : MachineData} (h : Inv pin e s t)
    (ctrl : Control 64) :
    Inv pin e { s with store := { s.store with control := ctrl } } t :=
  ⟨h.1, { h.2.1 with }, h.2.2⟩

end Kuno.Compiler
