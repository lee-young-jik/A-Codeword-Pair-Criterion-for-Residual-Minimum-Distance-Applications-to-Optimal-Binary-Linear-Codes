import Mathlib

/-! A fixed-word residual bound from two low-weight cutoffs.
No historical novelty claim. All words and puncturing maps are concrete.
-/
open scoped BigOperators

namespace ResidualSumset

abbrev Word (ι : Type*) := ι → ZMod 2

def bitWeight (a : ZMod 2) : ℕ := if a = 0 then 0 else 1

def weight {ι : Type*} [Fintype ι] (x : Word ι) : ℕ :=
  ∑ i, bitWeight (x i)

def puncture {ι : Type*} (c : Word ι) : Word ι →ₗ[ZMod 2] Word {i // c i = 0} where
  toFun x i := x i.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def residual {ι : Type*} (C : Submodule (ZMod 2) (Word ι)) (c : Word ι) :=
  C.map (puncture c)

def selfOrthogonal {ι : Type*} [Fintype ι]
    (C : Submodule (ZMod 2) (Word ι)) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ∑ i, x i * y i = 0

def low {ι : Type*} [Fintype ι]
    (C : Submodule (ZMod 2) (Word ι)) (a : ℕ) : Set (Word ι) :=
  {x | x ∈ C ∧ x ≠ 0 ∧ weight x < a}

def separated {ι : Type*} [Fintype ι]
    (C : Submodule (ZMod 2) (Word ι)) (c : Word ι) (a b : ℕ) : Prop :=
  ∀ x ∈ low C a, ∀ y ∈ low C b, x + y ≠ c

theorem puncture_weight {ι : Type*} [Fintype ι] (c x : Word ι) :
    weight (puncture c x) = ∑ i, if c i = 0 then bitWeight (x i) else 0 := by
  classical
  change (∑ i : {i // c i = 0}, bitWeight (x i)) = _
  rw [← Finset.sum_subtype (Finset.univ.filter (fun i => c i = 0))
    (by simp) (fun i => bitWeight (x i)), Finset.sum_filter]

theorem weight_pair {ι : Type*} [Fintype ι] (c x : Word ι) :
    weight x + weight (x + c) = weight c + 2 * weight (puncture c x) := by
  classical
  have h (a b : ZMod 2) :
      bitWeight a + bitWeight (a + b) =
        bitWeight b + 2 * (if b = 0 then bitWeight a else 0) := by
    fin_cases a <;> fin_cases b <;> decide
  rw [puncture_weight]
  simp only [weight, ← Finset.sum_add_distrib]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact h (x i) (c i)

theorem residual_even {ι : Type*} [Fintype ι]
    {C : Submodule (ZMod 2) (Word ι)} (hSO : selfOrthogonal C)
    {c x : Word ι} (hc : c ∈ C) (hx : x ∈ C) :
    Even (weight (puncture c x)) := by
  classical
  apply ZMod.natCast_eq_zero_iff_even.mp
  rw [puncture_weight, Nat.cast_sum]
  have h (a b : ZMod 2) :
      ((if b = 0 then bitWeight a else 0 : ℕ) : ZMod 2) = a*a + a*b := by
    fin_cases a <;> fin_cases b <;> decide
  simp_rw [h]
  rw [Finset.sum_add_distrib, hSO x hx x hx, hSO x hx c hc, zero_add]

theorem add_twice {ι : Type*} (x c : Word ι) : x + (x + c) = c := by
  funext i
  change x i + (x i + c i) = c i
  have h (a b : ZMod 2) : a + (a + b) = b := by
    fin_cases a <;> fin_cases b <;> decide
  exact h _ _

theorem puncture_self {ι : Type*} (c : Word ι) : puncture c c = 0 := by
  funext i
  exact i.property

theorem pair_lower_bound {ι : Type*} [Fintype ι]
    {C : Submodule (ZMod 2) (Word ι)} {c x : Word ι} {d a b : ℕ}
    (hmin : ∀ z ∈ C, z ≠ 0 → d ≤ weight z)
    (hsep : separated C c a b) (hc : c ∈ C) (hx : x ∈ C)
    (hx0 : x ≠ 0) (hxc0 : x + c ≠ 0) :
    min (d + b) (2 * a) ≤ weight x + weight (x + c) := by
  have hxc := C.add_mem hx hc
  have hd1 := hmin x hx hx0
  have hd2 := hmin (x + c) hxc hxc0
  have h1 := min_le_left (d + b) (2 * a)
  have h2 := min_le_right (d + b) (2 * a)
  by_cases hb1 : b ≤ weight x
  · omega
  by_cases hb2 : b ≤ weight (x + c)
  · omega
  have ha1 : a ≤ weight x := by
    by_contra! hn
    exact hsep x ⟨hx, hx0, hn⟩ (x + c) ⟨hxc, hxc0, by omega⟩ (add_twice x c)
  have ha2 : a ≤ weight (x + c) := by
    by_contra! hn
    apply hsep (x + c) ⟨hxc, hxc0, hn⟩ x ⟨hx, hx0, by omega⟩
    rw [add_comm, add_twice]
  omega

/-- The natural-number expression is the positive-part version of
`2 * ceil((min (d+b) (2*a) - wt c)/4)`.
The conclusion quantifies over actual nonzero words in the punctured code.
No hypothesis about the desired residual distance is assumed. -/
theorem residual_two_cutoff_bound {ι : Type*} [Fintype ι]
    {C : Submodule (ZMod 2) (Word ι)} {c : Word ι} {d a b : ℕ}
    (hSO : selfOrthogonal C)
    (hmin : ∀ x ∈ C, x ≠ 0 → d ≤ weight x)
    (hc : c ∈ C) (hsep : separated C c a b)
    (y : Word {i // c i = 0}) (hy : y ∈ residual C c) (hy0 : y ≠ 0) :
    2 * ((min (d + b) (2 * a) - weight c + 3) / 4) ≤ weight y := by
  obtain ⟨x, hx, rfl⟩ := hy
  have hx0 : x ≠ 0 := by
    intro h
    apply hy0
    simp [h]
  have hxc0 : x + c ≠ 0 := by
    intro h
    have hh := congrArg (puncture c) h
    rw [map_add, puncture_self, add_zero, map_zero] at hh
    exact hy0 hh
  have hp := pair_lower_bound hmin hsep hc hx hx0 hxc0
  have hw := weight_pair c x
  obtain ⟨t, ht⟩ := residual_even hSO hc hx
  omega

/-- General binary version: no self-orthogonality or parity assumption. -/
theorem residual_two_cutoff_binary {ι : Type*} [Fintype ι]
    {C : Submodule (ZMod 2) (Word ι)} {c : Word ι} {d a b : ℕ}
    (hmin : ∀ x ∈ C, x ≠ 0 → d ≤ weight x)
    (hc : c ∈ C) (hsep : separated C c a b)
    (y : Word {i // c i = 0}) (hy : y ∈ residual C c) (hy0 : y ≠ 0) :
    (min (d + b) (2 * a) - weight c + 1) / 2 ≤ weight y := by
  obtain ⟨x, hx, rfl⟩ := hy
  have hx0 : x ≠ 0 := by
    intro h
    apply hy0
    simp [h]
  have hxc0 : x + c ≠ 0 := by
    intro h
    have hh := congrArg (puncture c) h
    rw [map_add, puncture_self, add_zero, map_zero] at hh
    exact hy0 hh
  have hp := pair_lower_bound hmin hsep hc hx hx0 hxc0
  have hw := weight_pair c x
  omega

/-- Self-orthogonal specialization with explicit cutoff and deletion hypotheses.
The integer conclusion is exactly twice the ceiling of (M-w)/4,
since ceil(z/4) = (z+3)/4 for integer z (division rounded down).
The dimension hypothesis is unnecessary for the per-word bound. -/
theorem paper_main_theorem {ι : Type*} [Fintype ι]
    {C : Submodule (ZMod 2) (Word ι)} {c : Word ι} {d a b : ℕ}
    (hSO : selfOrthogonal C)
    (hmin : ∀ x ∈ C, x ≠ 0 → d ≤ weight x)
    (hc : c ∈ C) (hc0 : c ≠ 0)
    (hw : weight c < 2 * d) (hda : d ≤ a) (hab : a ≤ b)
    (hsep : separated C c a b) :
    ∀ y ∈ residual C c, y ≠ 0 →
      (2 : ℤ) * ((((min (d + b) (2 * a) : ℕ) : ℤ) -
        (weight c : ℤ) + 3) / 4) ≤ (weight y : ℤ) := by
  intro y hy hy0
  have hb := residual_two_cutoff_bound hSO hmin hc hsep y hy hy0
  have hm1 := min_le_left (d + b) (2 * a)
  have hm2 := min_le_right (d + b) (2 * a)
  have hm : 2 * d ≤ min (d + b) (2 * a) := le_min (by omega) (by omega)
  have hd := hmin c hc hc0
  -- Keep the factor two outside division: the bound is an even ceiling.
  omega

#print axioms residual_two_cutoff_binary
#print axioms paper_main_theorem

theorem residual_one_cutoff_bound {ι : Type*} [Fintype ι]
    {C : Submodule (ZMod 2) (Word ι)} {c : Word ι} {d a : ℕ}
    (hSO : selfOrthogonal C)
    (hmin : ∀ x ∈ C, x ≠ 0 → d ≤ weight x)
    (hc : c ∈ C) (hda : d ≤ a) (hsep : separated C c a a)
    (y : Word {i // c i = 0}) (hy : y ∈ residual C c) (hy0 : y ≠ 0) :
    2 * ((d + a - weight c + 3) / 4) ≤ weight y := by
  have hh : min (d + a) (2*a) = d + a := min_eq_left (by omega)
  simpa only [hh] using residual_two_cutoff_bound hSO hmin hc hsep y hy hy0

/-- The old kernel hypothesis supplies a single-cutoff separation certificate. -/
theorem kernel_implies_separated {ι : Type*} [Fintype ι]
    {C : Submodule (ZMod 2) (Word ι)} {c : Word ι} {δ : ℕ}
    (ell : Word ι →ₗ[ZMod 2] ZMod 2) (hc : ell c = 1)
    (hker : ∀ x ∈ C, x ≠ 0 → ell x = 0 → δ ≤ weight x) :
    separated C c δ δ := by
  intro x hx y hy heq
  have hx1 : ell x = 1 := by
    have hn : ell x ≠ 0 := by
      intro h0
      have := hker x hx.1 hx.2.1 h0
      exact (not_le_of_gt hx.2.2) this
    have h (z : ZMod 2) : z ≠ 0 → z = 1 := by
      revert z
      decide
    exact h _ hn
  have hy1 : ell y = 1 := by
    have hn : ell y ≠ 0 := by
      intro h0
      have := hker y hy.1 hy.2.1 h0
      exact (not_le_of_gt hy.2.2) this
    have h (z : ZMod 2) : z ≠ 0 → z = 1 := by
      revert z
      decide
    exact h _ hn
  have h := congrArg ell heq
  rw [map_add, hx1, hy1, hc] at h
  exact (by decide : (1 : ZMod 2) + 1 ≠ 1) h

#print axioms residual_two_cutoff_bound
#print axioms residual_one_cutoff_bound
#print axioms kernel_implies_separated



/-- A parent word with zero projection lies in the deletion span when wt(c) < 2d. -/
theorem puncture_eq_zero_iff {ι : Type*} [Fintype ι]
    {C : Submodule (ZMod 2) (Word ι)} {c x : Word ι} {d : ℕ}
    (hmin : ∀ z ∈ C, z ≠ 0 → d ≤ weight z)
    (hc : c ∈ C) (hw : weight c < 2 * d) (hx : x ∈ C) :
    puncture c x = 0 ↔ x = 0 ∨ x = c := by
  constructor
  · intro hz
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    right
    by_contra hxc
    have hadd : x + c ≠ 0 := by
      intro he
      apply hxc
      simpa [he] using add_twice x c
    have h₁ := hmin x hx hx0
    have h₂ := hmin (x + c) (C.add_mem hx hc) hadd
    have hpair := weight_pair c x
    rw [hz] at hpair
    have hzero : weight (0 : Word {i // c i = 0}) = 0 := by simp [weight, bitWeight]
    rw [hzero] at hpair
    omega
  · rintro (h | h)
    · rw [h, map_zero]
    · rw [h, puncture_self]

theorem residual_finrank {ι : Type*} [Fintype ι]
    {C : Submodule (ZMod 2) (Word ι)} {c : Word ι} {d : ℕ}
    (hmin : ∀ x ∈ C, x ≠ 0 → d ≤ weight x)
    (hc : c ∈ C) (hc0 : c ≠ 0) (hw : weight c < 2 * d) :
    Module.finrank (ZMod 2) (residual C c) + 1 = Module.finrank (ZMod 2) C := by
  let f := (puncture c).comp C.subtype
  let cc : C := ⟨c, hc⟩
  have hker : LinearMap.ker f = Submodule.span (ZMod 2) {cc} := by
    apply le_antisymm
    · intro x hx
      have hpx : puncture c (x : Word ι) = 0 := hx
      rcases (puncture_eq_zero_iff hmin hc hw x.property).mp hpx with h | h
      · have h' : x = 0 := Subtype.ext h
        rw [h']
        exact Submodule.zero_mem _
      · have h' : x = cc := Subtype.ext h
        rw [h']
        exact Submodule.subset_span (by simp)
    · rw [Submodule.span_le]
      intro x hx
      have h : x = cc := Set.mem_singleton_iff.mp hx
      subst x
      exact puncture_self c
  have hrange : LinearMap.range f = residual C c := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.val, x.property, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  have hcc : cc ≠ 0 := fun h => hc0 (congrArg Subtype.val h)
  have hrk := f.finrank_range_add_finrank_ker
  rw [hrange, hker, finrank_span_singleton hcc] at hrk
  exact hrk

theorem residual_length {ι : Type*} [Fintype ι] (c : Word ι) :
    Fintype.card {i // c i = 0} = Fintype.card ι - weight c := by
  classical
  have hs : weight c = Fintype.card {i // c i ≠ 0} := by
    unfold weight bitWeight
    rw [Fintype.card_subtype]
    simp [Finset.card_filter]
  rw [hs]
  simpa only [not_ne_iff] using Fintype.card_subtype_compl (fun i => c i ≠ 0)

def nonzeroWeights {ι : Type*} [Fintype ι]
    (C : Submodule (ZMod 2) (Word ι)) : Set ℕ :=
  {w | ∃ x ∈ C, x ≠ 0 ∧ weight x = w}

/-- Minimum nonzero weight, equal to the minimum distance of a nonzero linear code. -/
noncomputable def minDistance {ι : Type*} [Fintype ι]
    (C : Submodule (ZMod 2) (Word ι)) : ℕ :=
  sInf (nonzeroWeights C)

/-- The single-pair specialization: residual length, dimension, and distance. -/
theorem paper_binary_main_theorem {ι : Type*} [Fintype ι]
    {C : Submodule (ZMod 2) (Word ι)} {c : Word ι} {d a b : ℕ}
    (hk : 2 ≤ Module.finrank (ZMod 2) C)
    (hmin : ∀ x ∈ C, x ≠ 0 → d ≤ weight x)
    (hc : c ∈ C) (hc0 : c ≠ 0) (hw : weight c < 2 * d)
    (hda : d ≤ a) (hab : a ≤ b) (hsep : separated C c a b) :
    Fintype.card {i // c i = 0} = Fintype.card ι - weight c ∧
      Module.finrank (ZMod 2) (residual C c) = Module.finrank (ZMod 2) C - 1 ∧
      weight c < min (d + b) (2 * a) ∧
      (min (d + b) (2 * a) - weight c + 1) / 2 ≤ minDistance (residual C c) := by
  have hrank := residual_finrank hmin hc hc0 hw
  have hnonzero : residual C c ≠ ⊥ := Submodule.one_le_finrank_iff.mp (by omega)
  obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).mp hnonzero
  have hs : (nonzeroWeights (residual C c)).Nonempty := ⟨weight u, u, hu, hu0, rfl⟩
  obtain ⟨y, hy, hy0, he⟩ := Nat.sInf_mem hs
  have hbound := residual_two_cutoff_binary hmin hc hsep y hy hy0
  refine ⟨residual_length c, by omega, lt_min (by omega) (by omega), ?_⟩
  change _ ≤ sInf (nonzeroWeights (residual C c))
  rw [← he]
  exact hbound


/-- The sorted lift condition implements the strict cutoffs in the paper. -/
theorem separated_iff_lifts {ι : Type*} [Fintype ι]
    {C : Submodule (ZMod 2) (Word ι)} {c : Word ι} {a b : ℕ}
    (hc : c ∈ C) (hab : a ≤ b) :
    separated C c a b ↔ ∀ x ∈ C, x ≠ 0 → x + c ≠ 0 →
      a ≤ min (weight x) (weight (x + c)) ∨
        b ≤ max (weight x) (weight (x + c)) := by
  constructor
  · intro hsep x hx hx0 hxc0
    have hxc := C.add_mem hx hc
    by_contra! h
    rcases le_total (weight x) (weight (x + c)) with h₁ | h₂
    · rw [min_eq_left h₁, max_eq_right h₁] at h
      exact hsep x ⟨hx, hx0, h.1⟩ (x + c) ⟨hxc, hxc0, h.2⟩ (add_twice x c)
    · rw [min_eq_right h₂, max_eq_left h₂] at h
      exact hsep (x + c) ⟨hxc, hxc0, h.1⟩ x ⟨hx, hx0, h.2⟩
        (by rw [add_comm, add_twice])
  · intro h x hx y hy hxy
    have he : x + c = y := by rw [← hxy, add_twice]
    have hxc0 : x + c ≠ 0 := he.symm ▸ hy.2.1
    have h' := h x hx.1 hx.2.1 hxc0
    rw [he] at h'
    rcases h' with h₁ | h₂
    · exact (not_le_of_gt hx.2.2) (h₁.trans (min_le_left ..))
    · exact (not_le_of_gt (max_lt (hx.2.2.trans_le hab) hy.2.2)) h₂

def liftScore (d p q : ℕ) : ℕ :=
  max (2 * min p q) (d + max p q)

def liftScores {ι : Type*} [Fintype ι]
    (C : Submodule (ZMod 2) (Word ι)) (c : Word ι) (d : ℕ) : Set ℕ :=
  {t | ∃ x ∈ C, x ≠ 0 ∧ x + c ≠ 0 ∧ liftScore d (weight x) (weight (x + c)) = t}

def cutoffScores {ι : Type*} [Fintype ι]
    (C : Submodule (ZMod 2) (Word ι)) (c : Word ι) (d : ℕ) : Set ℕ :=
  {t | ∃ a b, d ≤ a ∧ a ≤ b ∧ separated C c a b ∧ min (d + b) (2 * a) = t}

/-- The smallest cutoffs that can certify a proposed lift-sum threshold. -/
theorem minimal_cutoffs_iff {ι : Type*} [Fintype ι]
    {C : Submodule (ZMod 2) (Word ι)} {c : Word ι} {d t : ℕ}
    (hc : c ∈ C) (ht : 2 * d ≤ t) :
    separated C c ((t + 1) / 2) (t - d) ↔ ∀ m ∈ liftScores C c d, t ≤ m := by
  rw [separated_iff_lifts hc (by omega)]
  constructor
  · rintro h _ ⟨x, hx, hx0, hxc0, rfl⟩
    rcases h x hx hx0 hxc0 with h' | h'
    · exact (show t ≤ 2 * min (weight x) (weight (x + c)) by omega).trans (le_max_left ..)
    · exact (show t ≤ d + max (weight x) (weight (x + c)) by omega).trans (le_max_right ..)
  · intro h x hx hx0 hxc0
    have hm := h _ ⟨x, hx, hx0, hxc0, rfl⟩
    unfold liftScore at hm
    by_contra! h'
    exact (not_le_of_gt (max_lt (by omega) (by omega))) hm

/-- The minimum pair score is the largest obtainable two-cutoff lift-sum bound. -/
theorem optimized_cutoff_isGreatest {ι : Type*} [Fintype ι]
    {C : Submodule (ZMod 2) (Word ι)} {c : Word ι} {d : ℕ}
    (hmin : ∀ x ∈ C, x ≠ 0 → d ≤ weight x)
    (hc : c ∈ C) (hne : (liftScores C c d).Nonempty) :
    IsGreatest (cutoffScores C c d) (sInf (liftScores C c d)) := by
  let t := sInf (liftScores C c d)
  have hmem : t ∈ liftScores C c d := Nat.sInf_mem hne
  have ht : 2 * d ≤ t := by
    obtain ⟨x, hx, hx0, hxc0, he⟩ := hmem
    have hd := le_min (hmin x hx hx0) (hmin (x + c) (C.add_mem hx hc) hxc0)
    rw [← he]
    exact (show 2 * d ≤ 2 * min (weight x) (weight (x + c)) by omega).trans (le_max_left ..)
  refine ⟨⟨(t + 1) / 2, t - d, by omega, by omega, ?_, ?_⟩, ?_⟩
  · exact (minimal_cutoffs_iff hc ht).mpr (fun _ hm => Nat.sInf_le hm)
  · rw [min_eq_left (by omega : d + (t - d) ≤ 2 * ((t + 1) / 2))]
    omega
  · rintro m ⟨a, b, _, hab, hsep, rfl⟩
    obtain ⟨x, hx, hx0, hxc0, he⟩ := hmem
    change min (d + b) (2 * a) ≤ t
    rw [← he]
    rcases (separated_iff_lifts hc hab).mp hsep x hx hx0 hxc0 with h | h
    · exact (min_le_right ..).trans
        ((show 2 * a ≤ 2 * min (weight x) (weight (x + c)) by omega).trans (le_max_left ..))
    · exact (min_le_left ..).trans
        ((show d + b ≤ d + max (weight x) (weight (x + c)) by omega).trans (le_max_right ..))


theorem classical_cutoffs_admissible {ι : Type*} [Fintype ι]
    {C : Submodule (ZMod 2) (Word ι)} {c : Word ι} {d : ℕ}
    (hmin : ∀ x ∈ C, x ≠ 0 → d ≤ weight x) :
    separated C c d d := by
  intro x hx _ _ _
  exact (not_lt_of_ge (hmin x hx.1 hx.2.1)) hx.2.2

theorem liftScores_nonempty {ι : Type*} [Fintype ι]
    {C : Submodule (ZMod 2) (Word ι)} {c : Word ι} {d : ℕ}
    (hk : 2 ≤ Module.finrank (ZMod 2) C)
    (hmin : ∀ x ∈ C, x ≠ 0 → d ≤ weight x)
    (hc : c ∈ C) (hc0 : c ≠ 0) (hw : weight c < 2 * d) :
    (liftScores C c d).Nonempty := by
  have hrank := residual_finrank hmin hc hc0 hw
  have hn : residual C c ≠ ⊥ := Submodule.one_le_finrank_iff.mp (by omega)
  obtain ⟨_, ⟨x, hx, rfl⟩, hn⟩ := (Submodule.ne_bot_iff _).mp hn
  have h := fun hz => hn ((puncture_eq_zero_iff hmin hc hw hx).mpr hz)
  have hx0 : x ≠ 0 := fun he => h (.inl he)
  have hxc0 : x + c ≠ 0 := by
    intro he
    exact h (.inr (by simpa [he] using add_twice x c))
  exact ⟨_, x, hx, hx0, hxc0, rfl⟩

/-- The closed-form score in Section 3.3 is attained and certifies the residual. -/
theorem paper_optimized_bound {ι : Type*} [Fintype ι]
    {C : Submodule (ZMod 2) (Word ι)} {c : Word ι} {d : ℕ}
    (hk : 2 ≤ Module.finrank (ZMod 2) C)
    (hmin : ∀ x ∈ C, x ≠ 0 → d ≤ weight x)
    (hc : c ∈ C) (hc0 : c ≠ 0) (hw : weight c < 2 * d) :
    let t := sInf (liftScores C c d)
    IsGreatest (cutoffScores C c d) t ∧
      (t - weight c + 1) / 2 ≤ minDistance (residual C c) := by
  dsimp only
  have hg := optimized_cutoff_isGreatest hmin hc (liftScores_nonempty hk hmin hc hc0 hw)
  refine ⟨hg, ?_⟩
  obtain ⟨a, b, ha, hab, hs, ht⟩ := hg.1
  have h := (paper_binary_main_theorem hk hmin hc hc0 hw ha hab hs).2.2.2
  rw [ht] at h
  exact h

/-- Corollary 3.2 applies whenever the residual is even. -/
theorem paper_even_corollary {ι : Type*} [Fintype ι]
    {C : Submodule (ZMod 2) (Word ι)} {c : Word ι} {d a b : ℕ}
    (hk : 2 ≤ Module.finrank (ZMod 2) C)
    (hmin : ∀ x ∈ C, x ≠ 0 → d ≤ weight x)
    (hc : c ∈ C) (hc0 : c ≠ 0) (hw : weight c < 2 * d)
    (hsep : separated C c a b)
    (heven : ∀ y ∈ residual C c, Even (weight y)) :
    2 * ((min (d + b) (2 * a) - weight c + 3) / 4) ≤ minDistance (residual C c) := by
  have hrank := residual_finrank hmin hc hc0 hw
  have hn : residual C c ≠ ⊥ := Submodule.one_le_finrank_iff.mp (by omega)
  obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).mp hn
  have hs : (nonzeroWeights (residual C c)).Nonempty := ⟨weight u, u, hu, hu0, rfl⟩
  obtain ⟨y, hy, hy0, hyw⟩ := Nat.sInf_mem hs
  obtain ⟨z, hz⟩ := heven y hy
  have h := residual_two_cutoff_binary hmin hc hsep y hy hy0
  change _ ≤ sInf (nonzeroWeights (residual C c))
  rw [← hyw]
  omega

#print axioms paper_binary_main_theorem
#print axioms paper_even_corollary
#print axioms paper_optimized_bound


theorem liftScore_slack {d p q : ℕ} (hd : d ≤ p) (hpq : p ≤ q) :
    p + q - liftScore d p q = min (q - p) (p - d) := by
  unfold liftScore
  rw [min_eq_left hpq, max_eq_right hpq]
  rcases le_total (2 * p) (d + q) with h | h
  · rw [max_eq_right h, min_eq_right (by omega)]
    omega
  · rw [max_eq_left h, min_eq_left (by omega)]
    omega

theorem theorem_3_1_strict_gain {t w old h : ℕ} (hw : w ≤ t)
    (hh : h = 1 ∨ h = 2) (hold : ∃ z, old = h * z) :
    old < h * ((t - w + (2 * h - 1)) / (2 * h)) ↔ w + 2 * old < t := by
  obtain ⟨z, rfl⟩ := hold
  rcases hh with rfl | rfl <;> omega

/-- The exact target test, stated using all parent pairs summing to c. -/
theorem paper_target_distance_iff {ι : Type*} [Fintype ι]
    {C : Submodule (ZMod 2) (Word ι)} {c : Word ι} {d D : ℕ}
    (hk : 2 ≤ Module.finrank (ZMod 2) C)
    (hmin : ∀ x ∈ C, x ≠ 0 → d ≤ weight x)
    (hc : c ∈ C) (hc0 : c ≠ 0) (hw : weight c < 2 * d) :
    D ≤ minDistance (residual C c) ↔
      ∀ x ∈ C, ∀ z ∈ C, x ≠ 0 → z ≠ 0 → x + z = c →
        weight c + 2 * D ≤ weight x + weight z := by
  have hcc : c + c = 0 := by simpa using add_twice c 0
  constructor
  · intro hD x hx z _ hx0 hz0 hsum
    have he : x + c = z := by rw [← hsum, add_twice]
    have hpx : puncture c x ≠ 0 := by
      intro hz
      rcases (puncture_eq_zero_iff hmin hc hw hx).mp hz with h | h
      · exact hx0 h
      · rw [h, hcc] at he
        exact hz0 he.symm
    have hmem : weight (puncture c x) ∈ nonzeroWeights (residual C c) :=
      ⟨puncture c x, ⟨x, hx, rfl⟩, hpx, rfl⟩
    have hDy : D ≤ weight (puncture c x) := hD.trans (Nat.sInf_le hmem)
    have hp := weight_pair c x
    rw [he] at hp
    omega
  · intro h
    have hrank := residual_finrank hmin hc hc0 hw
    have hn : residual C c ≠ ⊥ := Submodule.one_le_finrank_iff.mp (by omega)
    obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).mp hn
    have hs : (nonzeroWeights (residual C c)).Nonempty := ⟨weight u, u, hu, hu0, rfl⟩
    obtain ⟨_, ⟨x, hx, rfl⟩, hy0, he⟩ := Nat.sInf_mem hs
    have hx0 : x ≠ 0 := fun hz =>
    hy0 ((puncture_eq_zero_iff hmin hc hw hx).mpr (.inl hz))
    have hxc0 : x + c ≠ 0 := fun hz =>
      hy0 ((puncture_eq_zero_iff hmin hc hw hx).mpr (.inr (by
      simpa [hz] using add_twice x c)))
    have hxy := h x hx (x + c) (C.add_mem hx hc) hx0 hxc0 (add_twice x c)
    have hpair := weight_pair c x
    change D ≤ sInf (nonzeroWeights (residual C c))
    rw [← he]
    omega

#print axioms paper_target_distance_iff

/-- Near the classical lift sum, the pair criteria for the two tests coincide. -/
theorem stopping_lift_score_iff {d p q t w : ℕ}
    (hdp : d ≤ p) (hdq : d ≤ q) (ht : 2 * d < t) (ht' : t ≤ 2 * d + 4)
    (hsum : (p + q) % 2 = w % 2) (hpar : t % 2 = (w + 1) % 2) :
    t ≤ liftScore d p q ↔ t ≤ p + q := by
  unfold liftScore
  rcases le_total p q with hpq | hqp
  · rw [min_eq_left hpq, max_eq_right hpq, le_max_iff]
    omega
  · rw [min_eq_right hqp, max_eq_left hqp, le_max_iff]
    omega

/-- The first-improvement test in Proposition 3.4.
The baseline is at least the parity-adjusted classical guarantee for the candidate
and at most one above the basic classical integer bound. -/
theorem paper_stopping_test_iff {ι : Type*} [Fintype ι]
    {C : Submodule (ZMod 2) (Word ι)} {c : Word ι} {d h baseline : ℕ}
    (hk : 2 ≤ Module.finrank (ZMod 2) C)
    (hmin : ∀ x ∈ C, x ≠ 0 → d ≤ weight x)
    (hc : c ∈ C) (hc0 : c ≠ 0) (hw : weight c < 2 * d)
    (hh : h = 1 ∨ h = 2)
    (hdiv : ∀ y ∈ residual C c, h ∣ weight y)
    (hbase : h * ((2 * d - weight c + (2 * h - 1)) / (2 * h)) ≤ baseline)
    (hbase' : baseline ≤ d - weight c / 2 + 1) :
    let T := sInf (liftScores C c d)
    baseline < h * ((T - weight c + (2 * h - 1)) / (2 * h)) ↔
      baseline < minDistance (residual C c) := by
  let w := weight c
  let T := sInf (liftScores C c d)
  let t := w + 2 * (h * (baseline / h)) + 1
  change baseline < h * ((T - w + (2 * h - 1)) / (2 * h)) ↔
    baseline < minDistance (residual C c)
  have hne := liftScores_nonempty hk hmin hc hc0 hw
  obtain ⟨u, hu, hu0, huc0, he⟩ := Nat.sInf_mem hne
  have hdu := hmin u hu hu0
  have hdcu := hmin (u + c) (C.add_mem hu hc) huc0
  have hT : 2 * d ≤ T := by
    change _ ≤ sInf (liftScores C c d)
    rw [← he]
    unfold liftScore
    exact le_max_of_le_left (by omega)
  have ht : 2 * d < t := by rcases hh with rfl | rfl <;> dsimp [t] <;> omega
  have ht' : t ≤ 2 * d + 4 := by rcases hh with rfl | rfl <;> dsimp [t] <;> omega
  have hpar : t % 2 = (w + 1) % 2 := by
    rcases hh with rfl | rfl <;> dsimp [t] <;> omega
  have hscore : baseline < h * ((T - w + (2 * h - 1)) / (2 * h)) ↔ t ≤ T := by
    rcases hh with rfl | rfl <;> dsimp [t] <;> omega
  have htarget := paper_target_distance_iff (D := baseline + 1) hk hmin hc hc0 hw
  have hcompare : ∀ x ∈ C, x ≠ 0 → x + c ≠ 0 →
      (t ≤ liftScore d (weight x) (weight (x + c)) ↔
        w + 2 * (baseline + 1) ≤ weight x + weight (x + c)) := by
    intro x hx hx0 hxc0
    have hp := weight_pair c x
    have hsum : (weight x + weight (x + c)) % 2 = w % 2 := by omega
    rw [stopping_lift_score_iff (hmin x hx hx0)
      (hmin (x + c) (C.add_mem hx hc) hxc0) ht ht' hsum hpar]
    obtain ⟨v, hv⟩ := hdiv (puncture c x) ⟨x, hx, rfl⟩
    rcases hh with rfl | rfl <;> dsimp [t] <;> omega
  rw [hscore]
  constructor
  · intro h
    apply htarget.mpr
    intro x hx z _ hx0 hz0 hs
    have hez : x + c = z := by rw [← hs, add_twice]
    have hxc0 : x + c ≠ 0 := hez.symm ▸ hz0
    rw [← hez]
    have hm : liftScore d (weight x) (weight (x + c)) ∈ liftScores C c d :=
      ⟨x, hx, hx0, hxc0, rfl⟩
    exact (hcompare x hx hx0 hxc0).mp (h.trans (Nat.sInf_le hm))
  · intro h
    change t ≤ sInf (liftScores C c d)
    rw [← he]
    exact (hcompare u hu hu0 huc0).mpr
      (htarget.mp h u hu (u + c) (C.add_mem hu hc) hu0 huc0 (add_twice u c))

#print axioms paper_stopping_test_iff

/-- The canonical family of joint cutoff tests certifies the exact target
distance. Each test excludes one rectangle below the target lift sum. -/
theorem paper_joint_cutoffs_iff {ι : Type*} [Fintype ι]
    {C : Submodule (ZMod 2) (Word ι)} {c : Word ι} {d D : ℕ}
    (hk : 2 ≤ Module.finrank (ZMod 2) C)
    (hmin : ∀ x ∈ C, x ≠ 0 → d ≤ weight x)
    (hc : c ∈ C) (hc0 : c ≠ 0) (hw : weight c < 2 * d) :
    let t := weight c + 2 * D
    (∀ i, d ≤ i → i < (t + 1) / 2 → separated C c (i + 1) (t - i)) ↔
      D ≤ minDistance (residual C c) := by
  let t := weight c + 2 * D
  change (∀ i, d ≤ i → i < (t + 1) / 2 → separated C c (i + 1) (t - i)) ↔ _
  rw [paper_target_distance_iff hk hmin hc hc0 hw]
  change _ ↔ ∀ x ∈ C, ∀ z ∈ C, x ≠ 0 → z ≠ 0 → x + z = c →
    t ≤ weight x + weight z
  constructor
  · intro h x hx z hz hx0 hz0 hs
    let p := min (weight x) (weight z)
    let q := max (weight x) (weight z)
    have hpq : p ≤ q := min_le_max
    have hsum : p + q = weight x + weight z := by
      dsimp [p, q]
      omega
    have hdp : d ≤ p := le_min (hmin x hx hx0) (hmin z hz hz0)
    by_contra! hsmall
    have hi : p < (t + 1) / 2 := by omega
    have hcut := (separated_iff_lifts hc (by omega : p + 1 ≤ t - p)).mp (h p hdp hi)
    have he : x + c = z := by rw [← hs, add_twice]
    have hxc0 : x + c ≠ 0 := he.symm ▸ hz0
    have hcut := hcut x hx hx0 hxc0
    rw [he] at hcut
    change p + 1 ≤ p ∨ t - p ≤ q at hcut
    omega
  · intro h i _ hi
    apply (separated_iff_lifts hc (by omega : i + 1 ≤ t - i)).mpr
    intro x hx hx0 hxc0
    have hsum := h x hx (x + c) (C.add_mem hx hc) hx0 hxc0 (add_twice x c)
    omega

#print axioms paper_joint_cutoffs_iff

/-- The minimum in (2), computed from left to right along the cutoff family. -/
def jointLiftBound (previous : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 2 * previous
  | (a, b) :: rest => min (previous + b) (jointLiftBound a rest)

/-- A nonempty family with increasing left and decreasing right cutoffs. -/
def jointAdmissible {ι : Type*} [Fintype ι]
    (C : Submodule (ZMod 2) (Word ι)) (c : Word ι) (d : ℕ)
    (family : List (ℕ × ℕ)) : Prop :=
  family ≠ [] ∧
  family.Pairwise (fun u v => u.1 ≤ v.1 ∧ v.2 ≤ u.2) ∧
  ∀ ab ∈ family, d ≤ ab.1 ∧ ab.1 ≤ ab.2 ∧ separated C c ab.1 ab.2

theorem jointLiftBound_le_pair {p q : ℕ} (hpq : p ≤ q) (previous : ℕ)
    (family : List (ℕ × ℕ)) (hprev : previous ≤ p)
    (hcut : ∀ ab ∈ family, ab.1 ≤ p ∨ ab.2 ≤ q) :
    jointLiftBound previous family ≤ p + q := by
  induction family generalizing previous with
  | nil => simp only [jointLiftBound]; omega
  | cons ab rest ih =>
    obtain ⟨a, b⟩ := ab
    rcases hcut (a, b) (List.mem_cons_self) with ha | hb
    · exact (min_le_right _ _).trans (ih a ha fun ab h => hcut ab (List.mem_cons_of_mem _ h))
    · exact (min_le_left _ _).trans (by omega)

theorem two_d_le_jointLiftBound {d previous : ℕ} (hprev : d ≤ previous)
    (family : List (ℕ × ℕ)) (hcuts : ∀ ab ∈ family, d ≤ ab.1 ∧ ab.1 ≤ ab.2) :
    2 * d ≤ jointLiftBound previous family := by
  induction family generalizing previous with
  | nil => simp only [jointLiftBound]; omega
  | cons ab rest ih =>
    obtain ⟨a, b⟩ := ab
    have ⟨ha, hb⟩ := hcuts (a,b) List.mem_cons_self
    simp only [jointLiftBound]
    exact le_min (by omega) (ih ha fun ab h => hcuts ab (List.mem_cons_of_mem _ h))

@[simp] theorem jointLiftBound_single (d a b : ℕ) :
    jointLiftBound d [(a, b)] = min (d + b) (2 * a) := rfl

/-- The classical pair has no excluded pair below the parent minimum. -/
theorem classical_joint_pair {ι : Type*} [Fintype ι]
    {C : Submodule (ZMod 2) (Word ι)} {c : Word ι} {d : ℕ}
    (hmin : ∀ x ∈ C, x ≠ 0 → d ≤ weight x) :
    jointAdmissible C c d [(d, d)] := by
  simp [jointAdmissible, classical_cutoffs_admissible hmin]

/-- The ceiling formulas in the classical specialization of the corollary. -/
theorem classical_joint_rounding {d w : ℕ} (hw : w < 2*d) :
    (jointLiftBound d [(d, d)] - w + 1) / 2 = d - w / 2 ∧
      2 * ((jointLiftBound d [(d, d)] - w + 3) / 4) =
        2 * ((2*d - w + 3) / 4) := by
  rw [jointLiftBound_single, show min (d+d) (2*d) = 2*d by omega]
  omega

/-- The classical comparison survives rounding for every admissible family. -/
theorem joint_round_ge_classical {ι : Type*} [Fintype ι]
    {C : Submodule (ZMod 2) (Word ι)} {c : Word ι} {d h w : ℕ}
    {family : List (ℕ × ℕ)} (hh : h = 1 ∨ h = 2) (hf : jointAdmissible C c d family) :
    h * ((2*d - w + (2*h-1)) / (2*h)) ≤
      h * ((jointLiftBound d family - w + (2*h-1)) / (2*h)) := by
  have hM := two_d_le_jointLiftBound (d := d) (le_refl d) family fun ab hm =>
    ⟨(hf.2.2 ab hm).1, (hf.2.2 ab hm).2.1⟩
  rcases hh with rfl | rfl <;> omega

/-- The cutoff at position (i) excludes pairs below the target lift sum. -/
def canonicalJointFamily (t d : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | m + 1 => (d + 1, t - d) :: canonicalJointFamily t (d + 1) m

theorem mem_canonicalJointFamily {t d m : ℕ} {ab : ℕ × ℕ} :
    ab ∈ canonicalJointFamily t d m ↔
      ∃ i, d ≤ i ∧ i < d + m ∧ ab = (i+1, t-i) := by
  induction m generalizing d with
  | zero =>
    simp [canonicalJointFamily]
    omega
  | succ m ih =>
    rw [canonicalJointFamily, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨i, hi, hj, rfl⟩)
      · exact ⟨d, le_rfl, by omega, rfl⟩
      · exact ⟨i, by omega, by omega, rfl⟩
    · rintro ⟨i, hi, hj, rfl⟩
      by_cases h : i = d
      · exact .inl (by rw [h])
      · exact .inr ⟨i, by omega, by omega, rfl⟩

theorem canonicalJointFamily_ordered (t d m : ℕ) :
    (canonicalJointFamily t d m).Pairwise
      (fun u v => u.1 ≤ v.1 ∧ v.2 ≤ u.2) := by
  induction m generalizing d with
  | zero => simp [canonicalJointFamily]
  | succ m ih =>
    rw [canonicalJointFamily, List.pairwise_cons]
    refine ⟨?_, ih (d+1)⟩
    rintro ab hab
    obtain ⟨i, hi, _, rfl⟩ := mem_canonicalJointFamily.mp hab
    dsimp
    omega

theorem canonicalJointFamily_lift_ge {t d m : ℕ} (h : d + m = (t+1)/2) :
    t ≤ jointLiftBound d (canonicalJointFamily t d m) := by
  induction m generalizing d with
  | zero => simp only [canonicalJointFamily, jointLiftBound]; omega
  | succ m ih =>
    rw [canonicalJointFamily, jointLiftBound]
    exact le_min (by omega) (ih (d := d+1) (by omega))

/-- The parity-rounded bound in equation (2) for one cutoff family. -/
def jointDistanceBound (d w h : ℕ) (family : List (ℕ × ℕ)) : ℕ :=
  h * ((jointLiftBound d family - w + (2 * h - 1)) / (2 * h))

/-- Theorem 3.1. The residual has the stated parameters, every admissible family
gives a lower bound, and an admissible family attains the minimum distance. -/
theorem theorem_3_1 {ι : Type*} [Fintype ι]
    {C : Submodule (ZMod 2) (Word ι)} {c : Word ι} {d h : ℕ}
    (hk : 2 ≤ Module.finrank (ZMod 2) C)
    (hmin : ∀ x ∈ C, x ≠ 0 → d ≤ weight x)
    (hc : c ∈ C) (hc0 : c ≠ 0) (hw : weight c < 2 * d)
    (hh : h = 1 ∨ h = 2) (hdiv : ∀ y ∈ residual C c, h ∣ weight y) :
    Fintype.card {i // c i = 0} = Fintype.card ι - weight c ∧
      Module.finrank (ZMod 2) (residual C c) = Module.finrank (ZMod 2) C - 1 ∧
      (∀ family, jointAdmissible C c d family →
        jointDistanceBound d (weight c) h family ≤ minDistance (residual C c)) ∧
      (∃ family, jointAdmissible C c d family ∧
        jointDistanceBound d (weight c) h family = minDistance (residual C c)) := by
  -- Fix a minimum-weight nonzero residual word and its two preimages.
  have hrank := residual_finrank hmin hc hc0 hw
  have hn : residual C c ≠ ⊥ := Submodule.one_le_finrank_iff.mp (by omega)
  obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).mp hn
  have hs : (nonzeroWeights (residual C c)).Nonempty := ⟨weight u, u, hu, hu0, rfl⟩
  obtain ⟨y, hy, hy0, he⟩ := Nat.sInf_mem hs
  have hDdiv : h ∣ minDistance (residual C c) := by
    change h ∣ sInf (nonzeroWeights (residual C c))
    rw [← he]
    exact hdiv y hy
  obtain ⟨x, hx, rfl⟩ := hy
  change weight (puncture c x) = minDistance (residual C c) at he
  have hx0 : x ≠ 0 := fun hz =>
    hy0 ((puncture_eq_zero_iff hmin hc hw hx).mpr (.inl hz))
  have hxc0 : x + c ≠ 0 := fun hz =>
    hy0 ((puncture_eq_zero_iff hmin hc hw hx).mpr (.inr (by
      simpa [hz] using add_twice x c)))
  have hxWeight := hmin x hx hx0
  have hxcWeight := hmin (x + c) (C.add_mem hx hc) hxc0
  have hsum := weight_pair c x
  refine ⟨residual_length c, by omega, ?_, ?_⟩
  · -- Every admissible family bounds the sum of the two lift weights.
    intro family hf
    let p := min (weight x) (weight (x + c))
    let q := max (weight x) (weight (x + c))
    have hsmall : d ≤ p := le_min hxWeight hxcWeight
    have hpq : p ≤ q := min_le_max
    have hsort : p + q = weight x + weight (x + c) := by
      dsimp [p, q]
      omega
    have hM := jointLiftBound_le_pair hpq d family hsmall fun ab hm =>
      (separated_iff_lifts hc (hf.2.2 ab hm).2.1).mp (hf.2.2 ab hm).2.2 x hx hx0 hxc0
    have hMmin := two_d_le_jointLiftBound (d := d) (le_refl d) family fun ab hm =>
      ⟨(hf.2.2 ab hm).1, (hf.2.2 ab hm).2.1⟩
    obtain ⟨z, hz⟩ := hDdiv
    unfold jointDistanceBound
    rcases hh with rfl | rfl <;> omega
  · -- Construct a family whose lift-sum bound equals the minimum lift sum.
    let D := minDistance (residual C c)
    let t := weight c + 2 * D
    have ht : 2 * d ≤ t := by dsimp [t, D]; omega
    have round_eq : h * ((t - weight c + (2 * h - 1)) / (2 * h)) = D := by
      obtain ⟨z, hz⟩ := hDdiv
      rcases hh with rfl | rfl <;> dsimp [t] <;> omega
    by_cases hbase : t = 2 * d
    · refine ⟨[(d, d)], classical_joint_pair hmin, ?_⟩
      rw [jointDistanceBound, jointLiftBound_single,
          show min (d+d) (2*d) = 2*d by omega, ← hbase]
      exact round_eq
    · let m := (t + 1) / 2 - d
      have hm : 0 < m := by dsimp [m]; omega
      have hlen : d + m = (t + 1) / 2 := by dsimp [m]; omega
      obtain ⟨j, hjm⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
      let family := canonicalJointFamily t d m
      have hf : jointAdmissible C c d family := by
        refine ⟨?_, canonicalJointFamily_ordered t d m, ?_⟩
        · simp [family, hjm, canonicalJointFamily]
        · rintro ab hab
          obtain ⟨i, hi, hj, rfl⟩ := mem_canonicalJointFamily.mp hab
          refine ⟨by omega, by omega, ?_⟩
          exact (paper_joint_cutoffs_iff (D := D) hk hmin hc hc0 hw).mpr
            le_rfl i hi (by omega)
      have hlow : t ≤ jointLiftBound d family := canonicalJointFamily_lift_ge hlen
      have hhigh : jointLiftBound d family ≤ t := by
        simp only [family, hjm, canonicalJointFamily, jointLiftBound]
        exact (min_le_left _ _).trans (by omega)
      refine ⟨family, hf, ?_⟩
      rw [jointDistanceBound, le_antisymm hhigh hlow]
      exact round_eq

/-- Corollary 3.2. The bound from a single cutoff pair lies between
the parity-rounded classical bound and the actual residual distance. -/
theorem paper_single_pair_corollary {ι : Type*} [Fintype ι]
    {C : Submodule (ZMod 2) (Word ι)} {c : Word ι} {d h a b : ℕ}
    (hk : 2 ≤ Module.finrank (ZMod 2) C)
    (hmin : ∀ x ∈ C, x ≠ 0 → d ≤ weight x)
    (hc : c ∈ C) (hc0 : c ≠ 0) (hw : weight c < 2 * d)
    (hh : h = 1 ∨ h = 2) (hdiv : ∀ y ∈ residual C c, h ∣ weight y)
    (hda : d ≤ a) (hab : a ≤ b) (hsep : separated C c a b) :
    h * ((2 * d - weight c + (2 * h - 1)) / (2 * h)) ≤
        h * ((min (d + b) (2 * a) - weight c + (2 * h - 1)) / (2 * h)) ∧
      h * ((min (d + b) (2 * a) - weight c + (2 * h - 1)) / (2 * h)) ≤
        minDistance (residual C c) := by
  have hf : jointAdmissible C c d [(a, b)] := by
    simp [jointAdmissible, hda, hab, hsep]
  constructor
  · simpa only [jointLiftBound_single] using (joint_round_ge_classical (w := weight c) hh hf)
  · simpa only [jointDistanceBound, jointLiftBound_single] using
      (theorem_3_1 hk hmin hc hc0 hw hh hdiv).2.2.1 [(a, b)] hf

#print axioms theorem_3_1
#print axioms classical_joint_pair
#print axioms classical_joint_rounding
#print axioms paper_single_pair_corollary
#print axioms joint_round_ge_classical

alias paper_theorem_3_1 := theorem_3_1

alias residual_construction_with_certified_minimum_distance := theorem_3_1
alias strict_rounded_gain := theorem_3_1_strict_gain

end ResidualSumset
