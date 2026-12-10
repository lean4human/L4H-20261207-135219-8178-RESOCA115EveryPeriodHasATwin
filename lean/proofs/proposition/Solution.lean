import Target
import Orbit54
import Window51
import Window57

/-
The finite propagation and cyclic time-column lemmas adapt the corresponding
nine-twinStep arguments from The Omega Institute's FormentiKamilyaRule115.lean,
revision 1f44f6b3dceeb0d9166541bfe1ce609b63ab72ee, Apache-2.0.
-/

/-- Both layers have finite support, expressed with a common spatial bound. -/
private def FiniteTwinState (s : TwinState) : Prop :=
  ∃ M : ℤ, ∀ i : ℤ, i < -M ∨ M < i → s.1 i = false ∧ s.2 i = false

def zeroTwinState : TwinState := (fun _ => false, fun _ => false)

private theorem past_at_succ (s : TwinState) (n : ℕ) :
    (twinStep^[n + 1] s).1 = (twinStep^[n] s).2 := by
  rw [Function.iterate_succ_apply']
  rfl

private theorem current_at_succ (s : TwinState) (n : ℕ) (i : ℤ) :
    (twinStep^[n + 1] s).2 i =
      Bool.xor ((twinStep^[n] s).1 i)
        (!((twinStep^[n] s).2 i) || ((twinStep^[n] s).2 (i - 1) && !((twinStep^[n] s).2 (i + 1)))) := by
  rw [Function.iterate_succ_apply']
  rfl

theorem zero_period_three :
    twinStep^[3] zeroTwinState = zeroTwinState ∧
      ∀ q : ℕ, 0 < q → q < 3 → twinStep^[q] zeroTwinState ≠ zeroTwinState := by
  refine ⟨rfl, ?_⟩
  intro q hpos hlt
  have hphase : q = 1 ∨ q = 2 := by omega
  rcases hphase with rfl | rfl
  · intro heq
    have hcurrent : true = false := congrArg (fun s : TwinState => s.2 0) heq
    cases hcurrent
  · intro heq
    have hpast : true = false := congrArg (fun s : TwinState => s.1 0) heq
    cases hpast

private theorem zero_current (n : ℕ) (i : ℤ) :
    (twinStep^[n] zeroTwinState).2 i = (n % 3 == 1) := by
  have hphase : twinStep^[n] zeroTwinState = twinStep^[n % 3] zeroTwinState := calc
    twinStep^[n] zeroTwinState = twinStep^[n % 3 + 3 * (n / 3)] zeroTwinState :=
      congrArg (fun k : ℕ => twinStep^[k] zeroTwinState) (Nat.mod_add_div n 3).symm
    _ = twinStep^[n % 3] zeroTwinState := by
      rw [Function.iterate_add_apply, Function.iterate_mul,
        Function.iterate_fixed zero_period_three.1]
  rw [hphase]
  have hlt : n % 3 < 3 := Nat.mod_lt n (by decide)
  generalize n % 3 = r at hlt ⊢
  have hrs : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hrs with rfl | rfl | rfl <;> rfl

/-- At time n, the two layers agree with the uniform orbit outside the original bound plus n. -/
private theorem finite_propagation (s : TwinState) (M : ℤ)
    (hM : ∀ i : ℤ, i < -M ∨ M < i → s.1 i = false ∧ s.2 i = false)
    (n : ℕ) (i : ℤ) (hi : i < -(M + (n : ℤ)) ∨ M + (n : ℤ) < i) :
    (twinStep^[n] s).1 i = (twinStep^[n] zeroTwinState).1 i ∧
      (twinStep^[n] s).2 i = (twinStep^[n] zeroTwinState).2 i := by
  induction n generalizing i with
  | zero =>
    exact hM i (by omega)
  | succ n ih =>
    have hcenter := ih i (by omega)
    have hleft := ih (i - 1) (by omega)
    have hright := ih (i + 1) (by omega)
    constructor
    · simpa only [past_at_succ] using hcenter.2
    · rw [current_at_succ s n, current_at_succ zeroTwinState n,
        hcenter.1, hcenter.2, hleft.2, hright.2]

/-- The union of the two initial supports is finite exactly when both layers
vanish beyond a common spatial bound. -/
private theorem finite_support_iff (s : TwinState) :
    Set.Finite {i : ℤ | s.1 i = true ∨ s.2 i = true} ↔ FiniteTwinState s := by
  constructor
  · intro h
    obtain ⟨lo, hlo⟩ := h.bddBelow
    obtain ⟨hi, hhi⟩ := h.bddAbove
    refine ⟨max (-lo) hi, ?_⟩
    intro i houtside
    have hnot : i ∉ {j : ℤ | s.1 j = true ∨ s.2 j = true} := by
      intro hin
      have hl := hlo hin
      have hu := hhi hin
      change lo ≤ i at hl
      change i ≤ hi at hu
      have hleft := le_max_left (-lo) hi
      have hright := le_max_right (-lo) hi
      omega
    change ¬ (s.1 i = true ∨ s.2 i = true) at hnot
    simpa only [not_or, Bool.not_eq_true] using hnot
  · rintro ⟨M, hM⟩
    refine (Set.finite_Icc (a := -M) (b := M)).subset ?_
    intro i hin
    change s.1 i = true ∨ s.2 i = true at hin
    change -M ≤ i ∧ i ≤ M
    by_contra h
    have houtside : i < -M ∨ M < i := by omega
    obtain ⟨hPast, hCurrent⟩ := hM i houtside
    simp [hPast, hCurrent] at hin

private def TwinCyclic (C : ℤ → ℤ → Bool) : Prop :=
  ∀ i t, Bool.xor (C i (t - 1)) (C i (t + 1)) =
    (!(C i t) || (C (i - 1) t && !(C (i + 1) t)))

private def ThreePeriodic (f : ℤ → Bool) : Prop := Function.Periodic f 3

private def series (p : ℕ) (s : TwinState) (i t : ℤ) : Bool :=
  (twinStep^[(t % (p : ℤ)).toNat] s).2 i

private theorem series_periodic (p : ℕ) (s : TwinState) (i : ℤ) :
    Function.Periodic (series p s i) (p : ℤ) := by
  intro t
  simp [series, Int.add_emod_right]

private theorem series_cyclic {p : ℕ} (hp : 0 < p) (s : TwinState)
    (hreturn : twinStep^[p] s = s) : TwinCyclic (series p s) := by
  intro i t
  let u := t % (p : ℤ)
  have hP : (0 : ℤ) < p := by exact_mod_cast hp
  have hu₀ : 0 ≤ u := Int.emod_nonneg _ hP.ne'
  have hu₁ : u < (p : ℤ) := Int.emod_lt_of_pos _ hP
  have red (d : ℤ) : (t + d) % (p : ℤ) = (u + d) % (p : ℤ) := by
    dsimp [u]
    exact (Int.emod_add_emod t p d).symm
  have past : series p s i (t - 1) = (twinStep^[u.toNat] s).1 i := by
    unfold series
    rw [sub_eq_add_neg, red]
    by_cases hu : u = 0
    · rw [hu, zero_add]
      have hm : (-1 : ℤ) % (p : ℤ) = p - 1 := by
        rw [show (-1 : ℤ) = ((p : ℤ) - 1) - p by ring, Int.sub_emod_right,
          Int.emod_eq_of_lt (by omega) (by omega)]
      rw [hm]
      have h := congrArg (fun a : TwinState => a.1 i) hreturn
      have he : ((p : ℤ) - 1).toNat + 1 = p := by omega
      rw [← he, past_at_succ] at h
      exact h
    · have hlt : u + (-1 : ℤ) < p := by omega
      have hnonneg : 0 ≤ u + (-1 : ℤ) := by omega
      rw [Int.emod_eq_of_lt hnonneg hlt]
      have hidx : (u + (-1 : ℤ)).toNat + 1 = u.toNat := by omega
      calc
        _ = (twinStep^[(u + (-1 : ℤ)).toNat + 1] s).1 i :=
          (congrFun (past_at_succ s _) i).symm
        _ = _ := by rw [hidx]
  have next : series p s i (t + 1) = (twinStep^[u.toNat + 1] s).2 i := by
    unfold series
    rw [red]
    by_cases h : u + 1 = (p : ℤ)
    · rw [h, Int.emod_self]
      have he : u.toNat + 1 = p := by omega
      rw [he, hreturn]
      rfl
    · rw [Int.emod_eq_of_lt (by omega : 0 ≤ u + 1) (by omega : u + 1 < (p : ℤ))]
      rw [show (u + 1).toNat = u.toNat + 1 by omega]
  rw [past, next, current_at_succ]
  simp only [series, u, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

private theorem shifted_periodic_mod {f : ℤ → Bool} {d : ℤ}
    (h : Function.Periodic f d) (offset t : ℤ) : f (offset + t % d) = f (offset + t) := by
  have h' := h.int_mul (t / d) (offset + t % d)
  have ht : offset + t % d + (t / d) * d = offset + t := by
    linear_combination (Int.emod_add_mul_ediv t d)
  change f (offset + t % d + (t / d) * d) = f (offset + t % d) at h'
  rw [ht] at h'
  exact h'.symm

private def witnessIndex (p col : ℕ) (t : ℤ) : ℕ :=
  1 + col * p + (t % (if col ≥ 6 then 3 else (p : ℤ))).toNat

private def WindowTransition (p : ℕ) (z : ℕ → Bool) (col : ℕ) : Prop :=
  ∀ t : ℤ, Bool.xor (z (witnessIndex p col (t - 1))) (z (witnessIndex p col (t + 1))) =
    (!(z (witnessIndex p col t)) ||
      (z (witnessIndex p (col - 1) t) && !(z (witnessIndex p (col + 1) t))))

private def OuterColumn (p : ℕ) (z : ℕ → Bool) (col : ℕ) : Prop :=
  ∀ t : ℤ, z (witnessIndex p col t) ||
    Bool.xor (z (witnessIndex p col (t - 1))) (z (witnessIndex p col (t + 1))) = true

private def WindowCertificate (p : ℕ) : Prop :=
  ∀ z : ℕ → Bool, OuterColumn p z 0 → OuterColumn p z 7 →
    (∀ c, 1 ≤ c → c ≤ 6 → WindowTransition p z c) →
    z (witnessIndex p 5 0) ≠ z (witnessIndex p 5 3) → False

private theorem certificate51 : WindowCertificate 51 := by
  intro z hlo hhi ht hd
  exact windowContradiction51 z hlo hhi (ht 1 (by decide) (by decide))
    (ht 2 (by decide) (by decide)) (ht 3 (by decide) (by decide))
    (ht 4 (by decide) (by decide)) (ht 5 (by decide) (by decide))
    (ht 6 (by decide) (by decide)) hd

private theorem certificate57 : WindowCertificate 57 := by
  intro z hlo hhi ht hd
  exact windowContradiction57 z hlo hhi (ht 1 (by decide) (by decide))
    (ht 2 (by decide) (by decide)) (ht 3 (by decide) (by decide))
    (ht 4 (by decide) (by decide)) (ht 5 (by decide) (by decide))
    (ht 6 (by decide) (by decide)) hd

private theorem extend_window {p : ℕ} (hp : 3 < p)
    (certificate : WindowCertificate p) (C : ℤ → ℤ → Bool)
    (hC : TwinCyclic C) (hCp : ∀ i, Function.Periodic (C i) (p : ℤ))
    (i : ℤ) (h₆ : ThreePeriodic (C (i + 1))) (h₇ : ThreePeriodic (C (i + 2))) :
    ThreePeriodic (C i) := by
  intro t
  by_contra hd
  let z (j : ℕ) := C (i + (((j - 1) / p : ℕ) : ℤ) - 5) (t + (((j - 1) % p : ℕ) : ℤ))
  have hZ (c : ℕ) (x : ℤ) (hc : c ≤ 7) :
      z (witnessIndex p c x) = C (i + (c : ℤ) - 5) (t + x) := by
    let d : ℤ := if c ≥ 6 then 3 else (p : ℤ)
    have hd0 : 0 < d := by dsimp [d]; split <;> omega
    have hdp : d ≤ p := by dsimp [d]; split <;> omega
    have hxp := Int.emod_lt_of_pos x hd0
    have hx0 := Int.emod_nonneg x hd0.ne'
    let r := (x % d).toNat
    have hr : r < p := by dsimp [r]; omega
    have heq : 1 + c * p + r - 1 = r + p * c := by rw [Nat.mul_comm p c]; omega
    have h₁ : (1 + c * p + r - 1) / p = c := by
      rw [heq, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hr, zero_add]
    have h₂ : (1 + c * p + r - 1) % p = r := by
      rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
    change C (i + (((1 + c * p + r - 1) / p : ℕ) : ℤ) - 5)
      (t + (((1 + c * p + r - 1) % p : ℕ) : ℤ)) = _
    rw [h₁, h₂]
    change C (i + (c : ℤ) - 5) (t + ((x % d).toNat : ℤ)) = _
    rw [Int.toNat_of_nonneg hx0]
    by_cases hcd : c ≥ 6
    · have h' : c = 6 ∨ c = 7 := by omega
      rcases h' with rfl | rfl
      · change C (i + 6 - 5) (t + x % 3) = C (i + 6 - 5) (t + x)
        rw [show i + 6 - 5 = i + 1 by omega]
        exact shifted_periodic_mod h₆ t x
      · change C (i + 7 - 5) (t + x % 3) = C (i + 7 - 5) (t + x)
        rw [show i + 7 - 5 = i + 2 by omega]
        exact shifted_periodic_mod h₇ t x
    · have he : d = (p : ℤ) := by simp [d, hcd]
      rw [he]
      exact shifted_periodic_mod (hCp _) t x
  have transition (c : ℕ) (hc₁ : 1 ≤ c) (hc₂ : c ≤ 6) : WindowTransition p z c := by
    intro x
    rw [hZ _ _ (by omega), hZ _ _ (by omega), hZ _ _ (by omega),
      hZ _ _ (by omega), hZ _ _ (by omega)]
    rw [show t + (x - 1) = t + x - 1 by ring, show t + (x + 1) = t + x + 1 by ring,
      show i + ((c - 1 : ℕ) : ℤ) - 5 = i + (c : ℤ) - 5 - 1 by omega,
      show i + ((c + 1 : ℕ) : ℤ) - 5 = i + (c : ℤ) - 5 + 1 by omega]
    exact hC _ _
  have outer (c : ℕ) (hc : c ≤ 7) : OuterColumn p z c := by
    intro x
    rw [hZ _ _ hc, hZ _ _ hc, hZ _ _ hc,
      show t + (x - 1) = t + x - 1 by ring, show t + (x + 1) = t + x + 1 by ring, hC]
    cases C (i + (c : ℤ) - 5) (t + x) <;> rfl
  apply certificate z (outer 0 (by decide)) (outer 7 (by decide)) transition
  rw [hZ _ _ (by decide), hZ _ _ (by decide), add_zero]
  change C (i + 5 - 5) t ≠ C (i + 5 - 5) (t + 3)
  rw [show i + (5 : ℤ) - 5 = i by omega]
  exact fun h => hd h.symm

private theorem propagate_three {p : ℕ} (hp : 3 < p) (certificate : WindowCertificate p)
    (C : ℤ → ℤ → Bool) (hC : TwinCyclic C)
    (hCp : ∀ i, Function.Periodic (C i) (p : ℤ)) (M : ℤ)
    (hM : ∀ i, M < i → ThreePeriodic (C i)) : ∀ i, ThreePeriodic (C i) := by
  have extend (n : ℕ) : ∀ i : ℤ, M + 1 - (n : ℤ) ≤ i → ThreePeriodic (C i) := by
    induction n with
    | zero => intro i hi; exact hM i (by omega)
    | succ n ih =>
      intro i hi
      exact extend_window hp certificate C hC hCp i (ih (i + 1) (by omega))
        (ih (i + 2) (by omega))
  intro i
  exact extend (M + 1 - i).toNat i (by omega)

private theorem series_tail {p : ℕ} (hp : 0 < p) (hdiv : (3 : ℤ) ∣ (p : ℤ))
    (s : TwinState) (hs : FiniteTwinState s) :
    ∃ M : ℤ, ∀ i : ℤ, M < i → ThreePeriodic (series p s i) := by
  obtain ⟨M, hM⟩ := hs
  refine ⟨M + (p : ℤ), ?_⟩
  have hP : (0 : ℤ) < p := by exact_mod_cast hp
  intro i hi
  have hbg (t : ℤ) : series p s i t = (t % 3 == 1) := by
    let u := t % (p : ℤ)
    have hu₀ : 0 ≤ u := Int.emod_nonneg _ hP.ne'
    have hu₁ : u < p := Int.emod_lt_of_pos _ hP
    change (twinStep^[u.toNat] s).2 i = _
    rw [(finite_propagation s M hM _ i (.inr (by omega))).2, zero_current]
    have hm : ((u.toNat % 3 : ℕ) : ℤ) = t % 3 := by
      rw [Int.natCast_emod, Int.toNat_of_nonneg hu₀]
      exact Int.emod_emod_of_dvd t hdiv
    rw [← hm]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    omega
  intro t
  simp only [hbg, Int.add_emod_right]

private theorem timeN {p k : ℕ} (hk : k < p) (s : TwinState) (i : ℤ) :
    series p s i (k : ℤ) = (twinStep^[k] s).2 i := by
  unfold series
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]

private theorem timeNegOne {p : ℕ} (hp : 0 < p) (s : TwinState) (i : ℤ)
    (hreturn : twinStep^[p] s = s) : series p s i (-1) = s.1 i := by
  unfold series
  have he : (-1 : ℤ) % (p : ℤ) = (p : ℤ) - 1 := by
    rw [show (-1 : ℤ) = ((p : ℤ) - 1) - p by ring, Int.sub_emod_right,
      Int.emod_eq_of_lt (by omega) (by omega)]
  rw [he]
  exact (congrFun (past_at_succ s ((p : ℤ) - 1).toNat) i).symm.trans (by
    rw [show ((p : ℤ) - 1).toNat + 1 = p by omega, hreturn])

private theorem excludes_least {p : ℕ} (hp : 3 < p) (hdiv : (3 : ℤ) ∣ (p : ℤ))
    (certificate : WindowCertificate p) : ¬ TwinPeriod p := by
  rintro ⟨_, s, hs, hreturn, hleast⟩
  obtain ⟨M, hM⟩ := series_tail (by omega : 0 < p) hdiv s ((finite_support_iff s).mp hs)
  have hcols := propagate_three hp certificate (series p s) (series_cyclic (by omega) s hreturn)
    (series_periodic p s) M hM
  apply hleast 3 (by decide) hp
  apply Prod.ext
  · rw [past_at_succ]
    funext i
    have h := hcols i (-1)
    change series p s i (2 : ℤ) = series p s i (-1) at h
    exact ((timeN (p := p) (k := 2) (by omega) s i).symm.trans h).trans
      (timeNegOne (by omega) s i hreturn)
  · funext i
    have h := hcols i 0
    change series p s i (3 : ℤ) = series p s i 0 at h
    exact ((timeN (p := p) (k := 3) (by omega) s i).symm.trans h).trans
      (timeN (p := p) (k := 0) (by omega) s i)

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  change ∀ p : ℕ, TwinPeriod p → ∃ q : ℕ, TwinPeriod q ∧ (q = p + 3 ∨ p = q + 3) at h
  obtain ⟨q, hq, he | he⟩ := h 54 twinPeriod54
  · have hq' : q = 57 := by omega
    subst q
    exact excludes_least (by decide) (by decide) certificate57 hq
  · have hq' : q = 51 := by omega
    subst q
    exact excludes_least (by decide) (by decide) certificate51 hq
