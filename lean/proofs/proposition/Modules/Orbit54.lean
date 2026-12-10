import Mathlib.Data.Fin.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.ByContra

abbrev TwinState := (ℤ → Bool) × (ℤ → Bool)

def twinStep (s : TwinState) : TwinState :=
  (s.2, fun i =>
    Bool.xor (s.1 i) (!(s.2 i) || (s.2 (i - 1) && !(s.2 (i + 1)))))

def TwinPeriod (p : ℕ) : Prop :=
  0 < p ∧ ∃ s : TwinState, Set.Finite {i : ℤ | s.1 i = true ∨ s.2 i = true} ∧
    twinStep^[p] s = s ∧ ∀ j : ℕ, 0 < j → j < p → twinStep^[j] s ≠ s

private def background54 (t : Fin 54) : Bool := t.val % 3 == 1

private def masks54 : List ℕ := [8954422494887934, 4384013946087321, 11017764259271460, 5146971002709138, 8578285004515230, 2573485501354569, 4289142502257615]

/-- One bit for each of the 54 time slices, with a uniform background off the seven sites. -/
private def orbitColumn54 (i : ℤ) (t : Fin 54) : Bool :=
  if 0 ≤ i ∧ i < 7 then (masks54[i.toNat]?.getD 0).testBit t.val else background54 t

private theorem localOrbit54 :
    ∀ (i : Fin 9) (t : Fin 54),
      let j : ℤ := (i.val : ℤ) - 1
      Bool.xor (orbitColumn54 j (t + 53)) (orbitColumn54 j (t + 1)) =
        (!(orbitColumn54 j t) ||
          (orbitColumn54 (j - 1) t && !(orbitColumn54 (j + 1) t))) := by
  decide

private theorem backgroundRule54 :
    ∀ t : Fin 54, Bool.xor (background54 (t + 53)) (background54 (t + 1)) =
      !(background54 t) := by
  decide

private theorem orbitRule54 (i : ℤ) (t : Fin 54) :
    Bool.xor (orbitColumn54 i (t + 53)) (orbitColumn54 i (t + 1)) =
      (!(orbitColumn54 i t) || (orbitColumn54 (i - 1) t && !(orbitColumn54 (i + 1) t))) := by
  by_cases h : -1 ≤ i ∧ i ≤ 7
  · let j : Fin 9 := ⟨(i + 1).toNat, by omega⟩
    have hj : (j.val : ℤ) - 1 = i := by dsimp [j]; omega
    simpa only [hj] using localOrbit54 j t
  · have h0 : ¬ (0 ≤ i ∧ i < 7) := by omega
    have hl : ¬ (0 ≤ i - 1 ∧ i - 1 < 7) := by omega
    have hr : ¬ (0 ≤ i + 1 ∧ i + 1 < 7) := by omega
    simp only [orbitColumn54, ite_eq_right h0, ite_eq_right hl, ite_eq_right hr]
    rw [backgroundRule54]
    cases background54 t <;> decide

private def orbitState54 (t : Fin 54) : TwinState :=
  (fun i => orbitColumn54 i (t + 53), fun i => orbitColumn54 i t)

private theorem orbitStep54 (t : Fin 54) : twinStep (orbitState54 t) = orbitState54 (t + 1) := by
  have htime : t + 1 + (53 : Fin 54) = t := by
    apply Fin.ext
    simp only [Fin.val_add, Fin.val_one]
    omega
  apply Prod.ext
  · simp [twinStep, orbitState54, htime]
  · funext i
    have h := orbitRule54 i t
    change Bool.xor (orbitColumn54 i (t + 53))
      (!(orbitColumn54 i t) || (orbitColumn54 (i - 1) t && !(orbitColumn54 (i + 1) t))) =
      orbitColumn54 i (t + 1)
    rw [← h, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

private def time54 (n : ℕ) : Fin 54 := ⟨n % 54, by omega⟩

private theorem iterateOrbit54 (n : ℕ) :
    twinStep^[n] (orbitState54 0) = orbitState54 (time54 n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, orbitStep54]
    congr 1
    apply Fin.ext
    simp only [time54, Fin.val_add, Fin.val_one]
    omega

private theorem distinctOrbit54 :
    ∀ t : Fin 54, t ≠ 0 → ∃ i : Fin 7,
      orbitColumn54 (i.val : ℤ) (t + 53) ≠ orbitColumn54 (i.val : ℤ) 53 ∨
      orbitColumn54 (i.val : ℤ) t ≠ orbitColumn54 (i.val : ℤ) 0 := by
  decide

theorem twinPeriod54 : TwinPeriod 54 := by
  refine ⟨by decide, orbitState54 0, ?_, ?_, ?_⟩
  · refine (Set.finite_Icc (a := (0 : ℤ)) (b := 6)).subset ?_
    intro i hi
    by_contra h
    have h' : ¬ (0 ≤ i ∧ i < 7) := by
      simp only [Set.mem_Icc] at h
      omega
    simp [orbitState54, orbitColumn54, h', background54] at hi
  · exact iterateOrbit54 54
  · intro n hn hlt he
    rw [iterateOrbit54] at he
    have ht : time54 n ≠ 0 := by
      intro h
      have hv := congrArg Fin.val h
      change n % 54 = 0 at hv
      omega
    obtain ⟨i, h | h⟩ := distinctOrbit54 (time54 n) ht
    · exact h (congrArg (fun s : TwinState => s.1 (i.val : ℤ)) he)
    · exact h (congrArg (fun s : TwinState => s.2 (i.val : ℤ)) he)
