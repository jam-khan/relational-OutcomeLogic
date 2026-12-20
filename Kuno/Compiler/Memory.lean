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

/-- The caller sees a complete image by default. During execution only
pending scalar cells may differ, and even those must stay allocated. -/
structure Image (e : Env g) (s : State 64 g) (m : DataMem)
    (pending : Slot g → Prop := fun _ => False) (loan : Option (Loan g) := none)
    (bank : Bank g := []) : Prop where
  valid : Valid e
  frame : Framed e m
  space : ∀ c, e.live c → ∃ v, Has m (e.addr c) v
  ret : Has m (e.addr .ret) e.ra.toBitVec
  len : ∀ a, Has m (e.addr (.len a)) (num (e.size a))
  ptr : ∀ a, Has m (e.addr (.ptr a)) (e.base a)
  slot : ∀ i, ¬ pending i → Has m (e.addr (.slot i)) s.store.slot[i.val]
  size : ∀ a : Buffer g, s.store.mem[a.val].size = e.size a
  data : ∀ a : Buffer g, ∀ i, ∀ v, s.store.mem[a.val][i]? = some v →
    Has m (e.addr (.elt a i)) v
  backup : ∀ l, loan = some l →
    Has m (e.addr (.slot l.x)) (val e.entry .r12) ∧
    Has m (e.addr (.slot l.y)) (val e.entry .r13)
  kept : ∀ i r, (i, r) ∈ bank → Has m (e.addr (.slot i)) (val e.entry r.reg)
  count : s.cursor + s.tape.length = e.count
  tape : ∀ i, ∀ v, s.tape[i]? = some v → Has m (e.addr (.input (s.cursor+i))) (.ofFin v)

variable {e : Env g} {s : State 64 g} {c d : Cell g}
  {pending rest : Slot g → Prop} {loan : Option (Loan g)} {bank : Bank g}

theorem Pins.loan_ok {pin : Pins g} {l : Loan g} (h : pin.loan = some l) :
    pin.buffer = some l.buf ∧ l.x ≠ l.y ∧ pin.pending l.x ∧ pin.pending l.y := by
  unfold Pins.loan at h
  split at h <;> try contradiction
  rename_i a x y buf first second
  split at h <;> try contradiction
  rename_i ok
  cases h
  obtain ⟨wb, ne⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨buf, bne_iff_ne.mp ne, ⟨wb, .inl first⟩, wb, .inr second⟩

theorem Valid.other (h : Valid e) (hw : e.live d) (hr : e.live c)
    (diff : c ≠ d) (old : Has m (e.addr c) y) : Has (write m (e.addr d) x) (e.addr c) y :=
  old.keep (h.separate c d hr hw diff)

theorem Image.update (h : Image e s m pending loan bank) {st : Store 64 g}
    (hw : e.live d) (perm : writable d)
    (apart : ∀ l, loan = some l → Cell.slot l.x ≠ d ∧ Cell.slot l.y ≠ d)
    (free : ∀ i ∈ bank.map Prod.fst, Cell.slot i ≠ d)
    (slots : ∀ i, ¬ rest i → Has (write m (e.addr d) x) (e.addr (.slot i)) st.slot[i.val])
    (size : ∀ a : Buffer g, st.mem[a.val].size = e.size a)
    (data : ∀ a : Buffer g, ∀ i, ∀ v, st.mem[a.val][i]? = some v →
      Has (write m (e.addr d) x) (e.addr (.elt a i)) v) :
    Image e { s with store := st } (write m (e.addr d) x) rest loan bank := by
  refine ⟨h.valid, ?_, ?_, ?_, ?_, ?_, slots, size, data, ?_, ?_, h.count, ?_⟩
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
  · intro l hl
    obtain ⟨hx, hy⟩ := h.backup l hl
    obtain ⟨nx, ny⟩ := apart l hl
    exact ⟨h.valid.other hw trivial nx hx, h.valid.other hw trivial ny hy⟩
  · intro i r hr
    exact h.valid.other hw trivial (free i (List.mem_map_of_mem hr)) (h.kept i r hr)
  · intro i v hv
    have hc := h.count
    have hi := (List.getElem?_eq_some_iff.mp (show s.tape[i]? = some v from hv)).choose
    exact h.valid.other hw (show s.cursor + i < e.count by omega)
      (by rintro rfl; exact perm) (h.tape i v hv)

theorem Image.aux (h : Image e s m pending loan bank) (hw : e.live d)
    (aux : (∃ i, d = .tmp i) ∨ ∃ i, d = .out i) :
    Image e s (write m (e.addr d) x) pending loan bank := by
  apply h.update (st := s.store) hw _
    (by rcases aux with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp)
    (by rcases aux with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp) _ h.size
  · intro a i v hv
    have hi := (Array.getElem?_eq_some_iff.mp hv).choose
    rw [h.size] at hi
    exact h.valid.other hw hi (by rcases aux with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp)
      (h.data a i v hv)
  · rcases aux with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> trivial
  · intro i clean
    exact h.valid.other hw trivial
      (by rcases aux with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp) (h.slot i clean)

theorem Image.put (h : Image e s m pending loan bank) (i : Slot g) (v : W)
    (apart : ∀ l, loan = some l → l.x ≠ i ∧ l.y ≠ i) (free : i ∉ bank.map Prod.fst) :
    Image e { s with store := s.store.put i v } (write m (e.addr (.slot i)) v) pending loan bank := by
  apply h.update (d := .slot i) (st := s.store.put i v) trivial trivial
    (by simpa using apart) (by intro j hj eq; cases eq; exact free hj) _ h.size
  · intro a j x hx
    have hi := (Array.getElem?_eq_some_iff.mp hx).choose
    change j < s.store.mem[a.val].size at hi
    rw [h.size] at hi
    exact h.valid.other (d := .slot i) (c := .elt a j) trivial hi (by simp) (h.data a j x hx)
  · intro j clean
    by_cases eq : i = j
    · subst j
      simp only [Store.put, Vector.getElem_set_self]
      exact written ..
    · have ne : i.val ≠ j.val := fun he => eq (Fin.ext he)
      simp only [Store.put, Vector.getElem_set_ne i.isLt j.isLt ne]
      exact h.valid.other (d := .slot i) (c := .slot j) trivial trivial (by simp [Ne.symm eq]) (h.slot j clean)

theorem Image.relax (h : Image e s m pending loan bank) (incl : ∀ x, pending x → rest x) :
    Image e s m rest loan bank :=
  { h with slot := fun x clean => h.slot x (fun p => clean (incl x p)) }

theorem Image.defer (h : Image e s m pending loan bank) {i : Slot g} (hi : pending i) (v : W) :
    Image e { s with store := s.store.put i v } m pending loan bank := by
  refine { h with slot := ?_ }
  intro j clean
  have ne : i.val ≠ j.val := fun eq => clean ((Fin.ext eq : i = j) ▸ hi)
  simp only [Store.put, Vector.getElem_set_ne i.isLt j.isLt ne]
  exact h.slot j clean

theorem Image.stash (h : Image e s m pending) {i : Slot g} (hi : pending i) (v : W) :
    Image e s (write m (e.addr (.slot i)) v) pending := by
  have res := (h.put i v (by simp) (by simp)).defer hi s.store.slot[i.val]
  simpa [Store.put] using res

theorem Image.release (h : Image e s m pending loan) : Image e s m pending :=
  { h with backup := by simp }

/-- Writing a resident value restores this slot while preserving all other cells. -/
theorem Image.flush (i : Slot g) (h : Image e s m (fun j => some i = some j ∨ rest j)) :
    Image e s (write m (e.addr (.slot i)) s.store.slot[i.val]) rest := by
  have put := h.put i s.store.slot[i.val] (by simp) (by simp)
  simp only [Store.put, Vector.set_getElem_self] at put
  refine { put with slot := ?_ }
  intro j clean
  by_cases eq : i = j
  · subst j
    exact written ..
  exact put.slot j (by simp [eq, clean])

def replace (s : State 64 g) (a : Buffer g) (i : Nat) (v : W) : State 64 g :=
  let buf := s.store.mem[a.val].setIfInBounds i v
  { s with store := { s.store with mem := s.store.mem.set a.val buf } }

theorem Image.save (h : Image e s m pending loan bank) {a : Buffer g} {i : Nat} (perm : g.buffers.get a = .rw)
    (bound : i < e.size a) (v : W) :
    Image e (replace s a i v) (write m (e.addr (.elt a i)) v) pending loan bank := by
  refine h.update (d := .elt a i) (st := (replace s a i v).store) bound perm (by simp) (by simp) ?_ ?_ ?_
  · intro j clean
    exact h.valid.other (d := .elt a i) bound trivial (by simp) (h.slot j clean)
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

theorem Image.consume (h : Image e s m pending loan bank) {u : Fin (2 ^ 64)} {us : Tape 64}
    (ht : s.tape = u :: us) :
    Image e { s with cursor := s.cursor+1, tape := us } m pending loan bank := by
  refine { h with count := ?_, tape := ?_ }
  · have hc := h.count
    rw [ht, List.length_cons] at hc
    change s.cursor + 1 + us.length = _
    omega
  · intro i v hv
    have load := h.tape (i+1) v (by rw [ht, List.getElem?_cons_succ]; exact hv)
    rw [show s.cursor + (i+1) = s.cursor + 1 + i by omega] at load
    exact load

def Loan.value (l : Loan g) (e : Env g) := match l.peer with
  | none => num (e.size l.buf)
  | some a => e.base a

/-- Model the cached buffer data in R12 and R13 while the original values reside
in protected frame cells. `Held` separately accounts for the scalar registers. -/
def Env.expected (e : Env g) : Option (Loan g) → MachineData
  | none => e.entry
  | some l => set (set e.entry .r12 (e.base l.buf)) .r13 (l.value e)

def Regs (e : Env g) (cursor : Nat) (s : MachineData) (loan : Option (Loan g) := none) :=
  val s .rdi = val e.entry .rdi ∧ val s .rsi = val e.entry .rsi ∧
  val s .r8 = val e.entry .rdx ∧ val s .r9 = num cursor ∧
  val s .rsp = val e.entry .rsp ∧ s.df = e.entry.df ∧ Kraken.X64.SysV.SavedRegs (e.expected loan) s

def Mirrors (slot : Option (Slot g)) (buf : Option (Buffer g)) (value : Buffer g → W)
    (st : State 64 g) (v : W) :=
  (∀ x : Slot g, slot = some x → v = st.store.slot[x.val]) ∧
  (slot = none → ∀ a, buf = some a → v = value a)

def HoldsLimit (e : Env g) : Option (Buffer g) → W → Prop
  | none => fun _ => True
  | some a => fun v => v = num (e.size a)

/-- The allocation describes both scalar values and immutable buffer metadata. -/
def Cached (pin : Pins g) (e : Env g) (st : State 64 g) (t : MachineData) :=
  Mirrors pin.first pin.buffer (fun a => num (e.size a)) st (val t .r11) ∧
  Mirrors pin.second pin.buffer e.base st (val t .r10) ∧
  HoldsLimit e pin.bound (val t .rdx)

/-- The extra four registers are accounted for separately by Held. -/
def masked (e : Env g) (t : MachineData) :=
  { t with regs := { t.regs with
      r14 := e.entry.regs.r14, r15 := e.entry.regs.r15, rbx := e.entry.regs.rbx, rbp := e.entry.regs.rbp } }

private def readHome (a b c d : UInt64) : Home → W
  | .h14 => a.toBitVec
  | .h15 => b.toBitVec
  | .bx => c.toBitVec
  | .bp => d.toBitVec

def view (s : MachineData) := readHome s.regs.r14 s.regs.r15 s.regs.rbx s.regs.rbp

theorem view_eq (t : MachineData) (r : Home) : view t r = val t r.reg := by cases r <;> rfl

def Held (b : Bank g) (e : Env g) (st : State 64 g) (t : MachineData) :=
  (∀ x r, (x, r) ∈ b → view t r = st.store.slot[x.val]) ∧
  ∀ r, r ∉ b.map Prod.snd → view t r = view e.entry r

def deferred (pin : Pins g) (b : Bank g) (i : Slot g) :=
  pin.pending i ∨ i ∈ b.map Prod.fst

def Active (pin : Pins g) (b : Bank g) (e : Env g) (st : State 64 g) (s : MachineData) :=
  Regs e st.cursor (masked e s) pin.loan ∧ Image e st s.dmem (deferred pin b) pin.loan b ∧
    Cached pin e st s ∧ Held b e st s

abbrev Inv (pin : Pins g) (e : Env g) (st : State 64 g) (s : MachineData) :=
  Active pin pin.bank e st s

theorem Pins.compatible (pin : Pins g) : Compatible pin pin.bank := by
  unfold Pins.bank
  dsimp only
  split
  · assumption
  · simp [Compatible]

theorem bank_mem {i : Slot g} : i ∈ bank.map Prod.fst ↔ (bank.lookup i).isSome := by
  simp

theorem bank_hit {i : Slot g} {r : Home} (h : bank.lookup i = some r) : (i,r) ∈ bank := by
  obtain ⟨_, _, eq, _⟩ := List.lookup_eq_some_iff.mp h
  rw [eq]
  exact List.mem_append_right _ List.mem_cons_self

theorem Inv.extra {pin : Pins g} {t : MachineData} {i : Slot g} {r : Home}
    (iv : Inv pin e s t) (h : pin.bank.lookup i = some r) :
    val t r.reg = s.store.slot[i.val] := by
  rw [← view_eq]
  exact iv.2.2.2.1 i r (bank_hit h)

theorem Inv.loose {pin : Pins g} {t : MachineData} (h : Inv pin e s t) :
    Inv pin.loose e s t :=
  ⟨h.1, h.2.1, ⟨h.2.2.1.1, h.2.2.1.2.1, trivial⟩, h.2.2.2⟩

theorem Inv.scratchDX {pin : Pins g} {t : MachineData} (h : Inv pin e s t)
    (free : pin.bound = none) (v : W) : Inv pin e s (set t .rdx v) :=
  ⟨h.1, h.2.1, ⟨h.2.2.1.1, h.2.2.1.2.1, by simp [free, HoldsLimit]⟩, h.2.2.2⟩

theorem Inv.control {pin : Pins g} {t : MachineData} (h : Inv pin e s t)
    (ctrl : Control 64) :
    Inv pin e { s with store := { s.store with control := ctrl } } t :=
  ⟨h.1, { h.2.1 with }, h.2.2⟩

end Kuno.Compiler
