import OMAStatements.S_wp_hodge_conjecture
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Integral.TorusIntegral
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

-- prelude (verbatim, own namespaces): sections/prelude_baseball6438_HodgeSupport.lean
section StackPrelude0

/-!
# Hyperplanes avoiding a smooth projective variety

Credit: @Baseball6438. For a projective variety of complex dimension d, almost
every family of d+1 linear forms has no common projective zero on the variety.
We use the official projector and chart definitions and prove the resulting
top homological degree case for arbitrary rational cycles.
-/

open Set MeasureTheory
open scoped BigOperators
open OMA.S_wp_hodge_conjecture

namespace OMA.HodgeTopSupport

abbrev Rows (n d : ℕ) := Fin (d + 1) → Fin (n + 1) → ℂ

lemma normSum_ne_zero {n : ℕ} {w : Fin (n + 1) → ℂ} (hw : w ≠ 0) :
    (∑ j, w j * star (w j)) ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have hp : 0 < ∑ j, Complex.normSq (w j) := Finset.sum_pos'
    (fun j _ => Complex.normSq_nonneg _) ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩
  simpa only [Complex.star_def, Complex.mul_conj, ← Complex.ofReal_sum, ne_eq,
    Complex.ofReal_eq_zero] using hp.ne'

lemma projector_column_dot {n : ℕ} (z L : Fin (n + 1) → ℂ) (t : Fin (n + 1)) :
    (∑ i, L i * projPt z (i,t)) =
      (∑ i, L i * z i) * star (z t) / (∑ j, z j * star (z j)) := by
  simp only [projPt, ← mul_div_assoc, ← mul_assoc, Finset.sum_div, Finset.sum_mul]

/-- A linear equation on a projective point can be tested on any of its lifts. -/
lemma samePoint_preserves_zero {n : ℕ} {z w : Fin (n + 1) → ℂ}
    (hw : w ≠ 0) (he : projPt z = projPt w) (L : Fin (n + 1) → ℂ)
    (hz : ∑ i, L i * z i = 0) : ∑ i, L i * w i = 0 := by
  obtain ⟨t, ht⟩ : ∃ t, w t ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have h := congrArg (fun p : HSpace n => ∑ i, L i * p (i,t)) he
  change (∑ i, L i * projPt z (i,t)) = (∑ i, L i * projPt w (i,t)) at h
  rw [projector_column_dot, projector_column_dot, hz, zero_mul, zero_div] at h
  have hn := (div_eq_zero_iff.mp h.symm).resolve_right (normSum_ne_zero hw)
  exact (mul_eq_zero.mp hn).resolve_right (by simpa using ht)

/-- Read the chart parameter from the first d entries of the pivot column. -/
def chartParameters {n d : ℕ} (i : Fin (n + 1)) (M : Rows n d) : HChartSpace d :=
  fun a => M a.castSucc i

/-- Keep the other columns and solve each row equation for the pivot coefficient. -/
noncomputable def recoverRows {n d : ℕ} (g : HChartSpace d → (Fin (n + 1) → ℂ))
    (i : Fin (n + 1)) (M : Rows n d) : Rows n d :=
  fun j l => if l = i then
    -(∑ b : Fin n, M j (i.succAbove b) * g (chartParameters i M) (i.succAbove b)) /
      g (chartParameters i M) i
    else M j l

/-- The last pivot entry is unused, so the parameters lie in a null coordinate slice. -/
def patchDomain {n d : ℕ} (U : Set (HChartSpace d))
    (g : HChartSpace d → (Fin (n + 1) → ℂ)) (i : Fin (n + 1)) : Set (Rows n d) :=
  {M | M (Fin.last d) i = 0 ∧ chartParameters i M ∈ U ∧ g (chartParameters i M) i ≠ 0}

lemma domain_null {n d : ℕ} (U : Set (HChartSpace d))
    (g : HChartSpace d → (Fin (n + 1) → ℂ)) (i : Fin (n + 1)) :
    Measure.addHaar (patchDomain U g i) = 0 := by
  let S : Submodule ℝ (Rows n d) :=
    { carrier := {M | M (Fin.last d) i = 0}
      zero_mem' := rfl
      add_mem' := by intro a b ha hb; change a _ _ + b _ _ = 0; rw [ha, hb, add_zero]
      smul_mem' := by intro r a ha; change r • a _ _ = 0; rw [ha, smul_zero] }
  have hS : S ≠ ⊤ := by
    intro he
    have h1 : (fun _ _ => (1 : ℂ)) ∈ S := by rw [he]; trivial
    exact one_ne_zero (show (1 : ℂ) = 0 from h1)
  exact measure_mono_null (t := (S : Set (Rows n d))) (fun _ h => h.1) (Measure.addHaar_submodule Measure.addHaar S hS)

lemma patch_image_null {n d : ℕ} {U : Set (HChartSpace d)}
    {g : HChartSpace d → (Fin (n + 1) → ℂ)} (hU : IsOpen U)
    (hg : DifferentiableOn ℝ g U) (i : Fin (n + 1)) :
    Measure.addHaar (recoverRows g i '' patchDomain U g i) = 0 := by
  apply addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero Measure.addHaar _ (domain_null U g i)
  intro M hM
  apply DifferentiableAt.differentiableWithinAt
  have hp : DifferentiableAt ℝ (chartParameters (d := d) i) M := by
    unfold chartParameters
    fun_prop
  have hlift := ((hg _ hM.2.1).differentiableAt (hU.mem_nhds hM.2.1)).comp M hp
  have hc (t : Fin (n + 1)) :
      DifferentiableAt ℝ (fun A : Rows n d => g (chartParameters i A) t) M :=
    differentiableAt_pi.mp hlift t
  apply differentiableAt_pi.mpr
  intro j
  apply differentiableAt_pi.mpr
  intro l
  by_cases h : l = i
  · subst l
    simp only [recoverRows, ↓reduceIte, div_eq_mul_inv]
    apply DifferentiableAt.fun_mul _ ((hc i).inv hM.2.2)
    apply DifferentiableAt.neg
    apply DifferentiableAt.fun_sum
    intro b _
    exact DifferentiableAt.mul (by fun_prop) (hc (i.succAbove b))
  · simp only [recoverRows, if_neg h]
    fun_prop

/-- Encoding a bad matrix and its chart parameter recovers the original matrix. -/
lemma row_in_patch {n d : ℕ} {U : Set (HChartSpace d)}
    {g : HChartSpace d → (Fin (n + 1) → ℂ)} {u : HChartSpace d} (hu : u ∈ U)
    (i : Fin (n + 1)) (hi : g u i ≠ 0) (L : Rows n d)
    (hL : ∀ j, ∑ l, L j l * g u l = 0) :
    L ∈ recoverRows g i '' patchDomain U g i := by
  let M : Rows n d := fun j l => if l = i then Fin.lastCases (0 : ℂ) u j else L j l
  have hp : chartParameters i M = u := by funext a; simp [chartParameters, M]
  refine ⟨M, ⟨by simp [M], hp ▸ hu, hp ▸ hi⟩, ?_⟩
  funext j l
  by_cases h : l = i
  · subst l
    simp only [recoverRows, if_pos rfl, hp, M, Fin.succAbove_ne, if_false]
    apply (div_eq_iff hi).2
    have hs := hL j
    rw [Fin.sum_univ_succAbove _ i] at hs
    exact (neg_eq_iff_add_eq_zero).2 (by simpa [add_comm] using hs)
  · simp [recoverRows, M, h]

/-- Countably many chart patches suffice. In each patch, the bad matrices form a null set. -/
theorem smoothProj_smallSupport {n d : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X) :
    SmallSupport n d X := by
  classical
  obtain ⟨hAlg, _, hCharts⟩ := hX
  choose U V g h hu hv hxV himg hrest using fun x : X => hCharts x x.property
  obtain ⟨T, hT, hcov⟩ := TopologicalSpace.isOpen_iUnion_countable V hv
  let bad : Set (Rows n d) := ⋃ x ∈ T, ⋃ i : Fin (n + 1),
    recoverRows (g x) i '' patchDomain (U x) (g x) i
  have hbad : Measure.addHaar bad = 0 := by
    apply (measure_biUnion_null_iff hT).mpr
    intro x _
    apply measure_iUnion_null
    intro i
    exact patch_image_null (hu x).1 ((hu x).2.1.restrictScalars ℝ) i
  have hproper : bad ≠ univ := by
    intro he
    rw [he] at hbad
    exact (NeZero.ne (Measure.addHaar (univ : Set (Rows n d)))) hbad
  obtain ⟨L, hL⟩ := Set.nonempty_compl.mpr hproper
  refine ⟨hAlg, L, ?_⟩
  intro z hz hzX
  by_contra! hzero
  have hall : projPt z ∈ ⋃ x, V x := mem_iUnion.mpr ⟨⟨_, hzX⟩, hxV ⟨_, hzX⟩⟩
  rw [← hcov] at hall
  obtain ⟨x, hx, hvz⟩ := mem_iUnion₂.mp hall
  obtain ⟨u, huu, he⟩ : ∃ u ∈ U x, projPt (g x u) = projPt z := by
    have hz' : projPt z ∈ X ∩ V x := ⟨hzX, hvz⟩
    rw [← himg x] at hz'
    exact hz'
  have hw := ((hu x).2.2 u huu).1
  obtain ⟨i, hi⟩ : ∃ i, g x u i ≠ 0 := by
    by_contra! ha
    exact hw (funext ha)
  apply hL
  exact mem_iUnion₂.mpr ⟨x,hx, mem_iUnion.mpr ⟨i, row_in_patch huu i hi L
    (fun j => samePoint_preserves_zero hw he.symm (L j) (hzero j))⟩⟩

/-- In top degree the original cycle already has an algebraic support of the required size. -/
theorem topDegree {n d : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X)
    (c : Chain (2*d) (HSpace n)) (hc : ChainIn X c) (hcy : IsCycle c) :
    ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n d Y ∧
      ∃ a : Chain (2*d) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
        ∃ b : Chain (2*d+1) (HSpace n), ChainIn X b ∧ boundary (2*d) b = c - a := by
  refine ⟨X, Subset.rfl, smoothProj_smallSupport hX, c, hc, hcy, 0, ?_, ?_⟩
  · intro s hs
    exact (hs rfl).elim
  · simp

end OMA.HodgeTopSupport

/-!
## Smooth chains in arbitrary degree
-/

open Set MeasureTheory
open scoped BigOperators
open OMA.S_wp_hodge_conjecture OMA.HodgeTopSupport

namespace OMA.HodgeChainAvoidance

/-- The literal union of the simplex images with nonzero coefficients. -/
def carrier {n j : ℕ} (c : Chain j (HSpace n)) : Set (HSpace n) :=
  {p | ∃ s : ↥c.support, ∃ t, s.val t = p}

/-- The hyperplane part of SmallSupport holds for the carrier of every smooth 2k-chain. -/
theorem ae_avoids_carrier {n k : ℕ} {c : Chain (2*k) (HSpace n)} (hc : IsSmoothChain c) :
    ∀ᵐ L : Rows n k ∂Measure.addHaar, ∀ z : Fin (n+1) → ℂ, z ≠ 0 → projPt z ∈ carrier c →
      ∃ j, (∑ i, L j i * z i) ≠ 0 := by
  classical
  let e : HChartSpace k ≃L[ℝ] Param (2*k) := ContinuousLinearEquiv.ofFinrankEq (by
    simp [HChartSpace, Param, Module.finrank_pi_fintype, Complex.finrank_real_complex, Nat.mul_comm])
  choose G hG hGt using fun s : ↥c.support => hc s.val (Finsupp.mem_support_iff.mp s.property)
  let col (s : ↥c.support) (i : Fin (n+1)) (u : HChartSpace k) (l : Fin (n+1)) :=
    G s (e u) (l,i)
  have hg (s : ↥c.support) (i : Fin (n+1)) : Differentiable ℝ (col s i) := by
    intro u
    apply differentiableAt_pi.mpr
    intro l
    exact differentiableAt_pi.mp (((hG s 1).differentiable (by simp)).differentiableAt.comp u
      e.differentiableAt) (l,i)
  let bad : Set (Rows n k) := ⋃ s : ↥c.support, ⋃ i : Fin (n+1),
    recoverRows (col s i) i '' patchDomain univ (col s i) i
  have hbad : (Measure.addHaar : Measure (Rows n k)) bad = 0 := by
    apply measure_iUnion_null
    intro s
    apply measure_iUnion_null
    intro i
    exact patch_image_null isOpen_univ (hg s i).differentiableOn i
  have hgood : ∀ᵐ L : Rows n k ∂Measure.addHaar, L ∉ bad := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using hbad
  filter_upwards [hgood] with L hL
  rintro z hz ⟨s, t, ht⟩
  obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra! h
    exact hz (funext h)
  let u := e.symm (fun a => t.val a.succ)
  have hu : G s (e u) = projPt z := by simpa [u, ← ht] using hGt s t
  have he (l : Fin (n+1)) : col s i u l = projPt z (l,i) :=
    congrFun hu (l,i)
  have hp : col s i u i ≠ 0 := by
    rw [he]
    exact div_ne_zero (mul_ne_zero hi (by simpa using hi)) (normSum_ne_zero hz)
  by_contra! hzero
  apply hL
  refine mem_iUnion.mpr ⟨s, mem_iUnion.mpr ⟨i, row_in_patch (Set.mem_univ u) i hp L ?_⟩⟩
  intro j
  simp only [he, projector_column_dot, hzero j, zero_mul, zero_div]

theorem smallSupport_of_algebraic_carrier {n k : ℕ} {c : Chain (2*k) (HSpace n)}
    (hc : IsSmoothChain c) (ha : ProjAlg n (carrier c)) : SmallSupport n k (carrier c) :=
  ⟨ha, (ae_avoids_carrier hc).exists⟩

/-- A smooth homologous representative with algebraic carrier gives the required support. -/
theorem homologousAlgebraicCarrier_witness {n k : ℕ} {X : Set (HSpace n)}
    (c a : Chain (2*k) (HSpace n)) (b : Chain (2*k+1) (HSpace n))
    (hin : ChainIn X a) (hs : IsSmoothChain a) (hcy : IsCycle a)
    (ha : ProjAlg n (carrier a)) (hb : ChainIn X b) (he : boundary (2*k) b = c-a) :
    ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n k Y ∧
      ∃ a' : Chain (2*k) (HSpace n), ChainIn Y a' ∧ IsCycle a' ∧
        ∃ b' : Chain (2*k+1) (HSpace n), ChainIn X b' ∧ boundary (2*k) b' = c-a' := by
  refine ⟨carrier a, ?_, smallSupport_of_algebraic_carrier hs ha, a, ?_, hcy, b, hb, he⟩
  · rintro _ ⟨s, t, rfl⟩
    exact hin s.val (Finsupp.mem_support_iff.mp s.property) t
  · intro s h t
    exact ⟨⟨s, Finsupp.mem_support_iff.mpr h⟩, t, rfl⟩

end OMA.HodgeChainAvoidance

/-!
## Two planes in a smooth quadric fourfold

The two planes share a line. Their union has equations z₃ = z₄ = z₂z₅ = 0.
The forms z₀, z₁, z₂ + z₅ witness the required bound on its dimension.
-/

open Set OMA.S_wp_hodge_conjecture OMA.HodgeTopSupport
open scoped BigOperators

namespace OMA.HodgeQuadric

abbrev Vec := Fin 6 → ℂ

def quadric : Set (HSpace 5) :=
  {x | ∃ z : Vec, z ≠ 0 ∧ projPt z = x ∧ z 0 * z 3 + z 1 * z 4 + z 2 * z 5 = 0}

def twoPlanes : Set (HSpace 5) :=
  {x | ∃ z : Vec, z ≠ 0 ∧ projPt z = x ∧ z 3 = 0 ∧ z 4 = 0 ∧ z 2 * z 5 = 0}

theorem twoPlanes_subset_quadric : twoPlanes ⊆ quadric := by
  rintro x ⟨z, hz, he, h3, h4, h25⟩
  exact ⟨z, hz, he, by rw [h3, h4, h25]; simp⟩

theorem twoPlanes_algebraic : ProjAlg 5 twoPlanes := by
  let P (i : Fin 6) : MvPolynomial (Fin 6) ℂ := MvPolynomial.X i
  refine ⟨{P 3, P 4, P 2 * P 5}, ?_, ?_⟩
  · intro f hf
    rcases hf with rfl | rfl | h
    · exact ⟨1, MvPolynomial.isHomogeneous_X ℂ _⟩
    · exact ⟨1, MvPolynomial.isHomogeneous_X ℂ _⟩
    · rw [Set.mem_singleton_iff] at h
      subst f
      exact ⟨1 + 1, (MvPolynomial.isHomogeneous_X ℂ _).mul (MvPolynomial.isHomogeneous_X ℂ _)⟩
  · intro x
    constructor
    · rintro ⟨z, hz, he, h3, h4, h25⟩
      refine ⟨z, hz, he, ?_⟩
      intro f hf
      rcases hf with rfl | rfl | h
      · simpa [P] using h3
      · simpa [P] using h4
      · rw [Set.mem_singleton_iff] at h
        subst f
        simpa [P] using h25
    · rintro ⟨z, hz, he, heq⟩
      exact ⟨z, hz, he, by simpa [P] using heq (P 3) (by simp),
        by simpa [P] using heq (P 4) (by simp),
        by simpa [P] using heq (P 2 * P 5) (by simp)⟩

def coordinate (j i : Fin 6) : ℂ := if i = j then 1 else 0

lemma coordinate_sum (z : Vec) (j : Fin 6) : ∑ i, coordinate j i * z i = z j := by
  simp [coordinate, ite_mul]

lemma same_zero_coordinate {z w : Vec} (hz : z ≠ 0) (he : projPt w = projPt z)
    (j : Fin 6) (hj : w j = 0) : z j = 0 := by
  rw [← coordinate_sum z j]
  exact samePoint_preserves_zero hz he _ (by rwa [coordinate_sum])

def forms (j : Fin 3) (i : Fin 6) : ℂ :=
  if j = 0 then coordinate 0 i else if j = 1 then coordinate 1 i
  else coordinate 2 i + coordinate 5 i

theorem twoPlanes_smallSupport : SmallSupport 5 2 twoPlanes := by
  refine ⟨twoPlanes_algebraic, forms, ?_⟩
  intro z hz hzY
  obtain ⟨w, _, he, hw3, hw4, hw25⟩ := hzY
  by_contra! h
  have h0 : z 0 = 0 := by simpa [forms, coordinate_sum] using h 0
  have h1 : z 1 = 0 := by simpa [forms, coordinate_sum] using h 1
  have h25 : z 2 + z 5 = 0 := by
    simpa [forms, add_mul, Finset.sum_add_distrib, coordinate_sum] using h 2
  have h3 := same_zero_coordinate hz he 3 hw3
  have h4 := same_zero_coordinate hz he 4 hw4
  have hz25 : z 2 = 0 ∧ z 5 = 0 := by
    rcases mul_eq_zero.mp hw25 with h | h
    · have ha := same_zero_coordinate hz he 2 h
      exact ⟨ha, by simpa [ha] using h25⟩
    · have hb := same_zero_coordinate hz he 5 h
      exact ⟨by simpa [hb] using h25, hb⟩
  apply hz
  funext i
  fin_cases i <;> first | exact h0 | exact h1 | exact hz25.1 | exact h3 | exact h4 | exact hz25.2

end OMA.HodgeQuadric

end StackPrelude0

/-!
# Simplicial Stokes' Theorem and Period-Vanishing Bridge for `wp-hodge-conjecture`

Kernel-verified bridge against the exact merged definitions in
`OMAStatements.S_wp_hodge_conjecture` (`statements/wp-hodge-conjecture.lean`).

Main theorems:
1. `simplexPeriod_eq_of_extension`: independence of `simplexPeriod` from `Classical.choose`.
2. `stokes_simplex`: exact Simplicial Stokes' Theorem connecting `boundary`, `simplexPeriod`,
   and `extDeriv` for every smooth ambient form and smooth `(m+1)`-simplex.
3. `period_boundary_eq_zero`: `OffDiagonalTest X d k ω` implies `period ω (boundary (2 * k) b) = 0`
   for every smooth `(2*k+1)`-chain `b` in `X` (`SmoothProj n d X`).
4. `period_vanishes_on_smooth_subvariety` & `hodge_necessity_smooth`: necessity direction of
   the Hodge conjecture on smooth `k`-dimensional projective subvarieties `Y ⊆ X`.
-/

namespace OMA.HodgeStokesBridge

open Set MeasureTheory OMA.S_wp_hodge_conjecture
open scoped BigOperators

/-! ## Layer 1: Simplex Geometry, Smooth-Extension Uniqueness & Face Affine Maps -/

lemma convex_stdSimplex (m : ℕ) : Convex ℝ (stdSimplex m) := by
  intro u hu v hv a b ha hb hab
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hu.1 i)) (mul_nonneg hb (hv.1 i)), ?_⟩
  calc
    ∑ i : Fin m, (a • u + b • v) i
        = a * (∑ i, u i) + b * (∑ i, v i) := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum]
    _ ≤ a * 1 + b * 1 := by
          gcongr
          · exact hu.2
          · exact hv.2
    _ = 1 := by linarith

lemma interior_stdSimplex_nonempty (m : ℕ) : (interior (stdSimplex m)).Nonempty := by
  let U : Set (Param m) := {u | (∀ i, 0 < u i) ∧ ∑ i, u i < 1}
  have hU_open : IsOpen U := by
    have h1 : IsOpen {u : Param m | ∀ i, 0 < u i} := by
      have : {u : Param m | ∀ i, 0 < u i} = ⋂ i : Fin m, {u : Param m | 0 < u i} := by
        ext u; simp
      rw [this]
      exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
    have h2 : IsOpen {u : Param m | ∑ i, u i < 1} :=
      isOpen_lt (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
    exact h1.inter h2
  have hU_sub : U ⊆ stdSimplex m := fun u hu => ⟨fun i => (hu.1 i).le, hu.2.le⟩
  let p : Param m := fun _ => (1 : ℝ) / ((m : ℝ) + 2)
  have hp : p ∈ U := by
    refine ⟨fun _ => by positivity, ?_⟩
    simp only [p, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hpos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    rw [mul_one_div, div_lt_one hpos]
    linarith
  exact ⟨p, interior_maximal hU_sub hU_open hp⟩

lemma uniqueDiffOn_stdSimplex (m : ℕ) : UniqueDiffOn ℝ (stdSimplex m) :=
  uniqueDiffOn_convex (convex_stdSimplex m) (interior_stdSimplex_nonempty m)

lemma isCompact_stdSimplex (m : ℕ) : IsCompact (stdSimplex m) := by
  have hclosed : IsClosed (stdSimplex m) := by
    have h1 : IsClosed {u : Param m | ∀ i, 0 ≤ u i} := by
      have : {u : Param m | ∀ i, 0 ≤ u i} = ⋂ i : Fin m, {u : Param m | 0 ≤ u i} := by
        ext u; simp
      rw [this]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed {u : Param m | ∑ i, u i ≤ 1} :=
      isClosed_le (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
    exact h1.inter h2
  have hsub : stdSimplex m ⊆ Set.pi Set.univ (fun _ : Fin m => Set.Icc (0 : ℝ) 1) := by
    intro u hu i _
    refine ⟨hu.1 i, ?_⟩
    calc u i ≤ ∑ j : Fin m, u j :=
          Finset.single_le_sum (fun j _ => hu.1 j) (Finset.mem_univ i)
      _ ≤ 1 := hu.2
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub

lemma measurableSet_stdSimplex (m : ℕ) : MeasurableSet (stdSimplex m) :=
  (isCompact_stdSimplex m).isClosed.measurableSet

/-- Lift an affine point `u ∈ stdSimplex m` to `BarySimplex m` by inserting `1 - ∑ u` at vertex 0. -/
def toBary {m : ℕ} (u : Param m) (hu : u ∈ stdSimplex m) : BarySimplex m :=
  ⟨Fin.cons (1 - ∑ i, u i) u, by
    refine ⟨fun i => ?_, ?_⟩
    · refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.cons_zero]; linarith [hu.2]
      · simp only [Fin.cons_succ]; exact hu.1 j
    · simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      ring⟩

lemma toBary_succ {m : ℕ} (u : Param m) (hu : u ∈ stdSimplex m) :
    (fun i : Fin m => (toBary u hu).val i.succ) = u := by
  funext i; rfl

lemma bary_mem_stdSimplex {m : ℕ} (t : BarySimplex m) :
    (fun i : Fin m => t.val i.succ) ∈ stdSimplex m := by
  refine ⟨fun i => t.property.1 i.succ, ?_⟩
  have hsum := t.property.2
  rw [Fin.sum_univ_succ] at hsum
  linarith [t.property.1 0]

lemma fderiv_eqOn_stdSimplex {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g₁ g₂ : Param m → E}
    (h₁ : Differentiable ℝ g₁) (h₂ : Differentiable ℝ g₂)
    (heq : EqOn g₁ g₂ (stdSimplex m)) :
    EqOn (fderiv ℝ g₁) (fderiv ℝ g₂) (stdSimplex m) := by
  intro t ht
  have hU := uniqueDiffOn_stdSimplex m t ht
  rw [← (h₁ t).fderivWithin hU, ← (h₂ t).fderivWithin hU]
  exact fderivWithin_congr heq (heq ht)

/-- Any smooth extension of `s` computes `simplexPeriod ω s` identically. -/
theorem simplexPeriod_eq_of_extension {n m : ℕ} (ω : AmbientForm (HSpace n) m)
    {s : Simplex m (HSpace n)} {g : Param m → HSpace n}
    (hg : ∀ r : ℕ, ContDiff ℝ r g)
    (hgs : ∀ t : BarySimplex m, g (fun i => t.val i.succ) = s t) :
    simplexPeriod ω s =
      ∫ t in stdSimplex m, ω (g t) (fun i => fderiv ℝ g t (Pi.single i (1 : ℝ))) := by
  have hs : IsSmoothSimplex s := ⟨g, hg, hgs⟩
  have hext : simplexExtension s = Classical.choose hs := by
    simp [simplexExtension, hs]
  have hspec := Classical.choose_spec hs
  have heq : EqOn (simplexExtension s) g (stdSimplex m) := by
    intro u hu
    rw [hext]
    have h1 := hspec.2 (toBary u hu)
    have h2 := hgs (toBary u hu)
    simpa [toBary_succ] using h1.trans h2.symm
  have hd_ext : Differentiable ℝ (simplexExtension s) := by
    rw [hext]
    exact (hspec.1 1).differentiable one_ne_zero
  have hd_g : Differentiable ℝ g := (hg 1).differentiable one_ne_zero
  have hfd := fderiv_eqOn_stdSimplex hd_ext hd_g heq
  unfold simplexPeriod
  refine setIntegral_congr_fun (measurableSet_stdSimplex m) fun t ht => ?_
  rw [heq ht, hfd ht]

/-- Affine parameterization of the `i`-th face of `stdSimplex (m + 1)`. -/
def faceAff (m : ℕ) (i : Fin (m + 2)) : Param m → Param (m + 1) :=
  Fin.cases
    (fun u => Fin.cons (1 - ∑ a : Fin m, u a) u)
    (fun j u => j.insertNth (0 : ℝ) u)
    i

lemma faceAff_zero (m : ℕ) (u : Param m) :
    faceAff m 0 u = Fin.cons (1 - ∑ a : Fin m, u a) u := rfl

lemma faceAff_succ (m : ℕ) (j : Fin (m + 1)) (u : Param m) :
    faceAff m j.succ u = j.insertNth (0 : ℝ) u := rfl

lemma contDiff_faceAff (m : ℕ) (i : Fin (m + 2)) (r : ℕ) : ContDiff ℝ r (faceAff m i) := by
  rw [contDiff_pi]
  intro b
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [faceAff_zero]
    refine Fin.cases ?_ (fun a => ?_) b
    · simp only [Fin.cons_zero]
      exact contDiff_const.sub (ContDiff.sum fun a _ => contDiff_apply ℝ ℝ a)
    · simp only [Fin.cons_succ]
      exact contDiff_apply ℝ ℝ a
  · simp only [faceAff_succ]
    refine Fin.succAboveCases j ?_ (fun a => ?_) b
    · simp only [Fin.insertNth_apply_same]
      exact contDiff_const
    · simp only [Fin.insertNth_apply_succAbove]
      exact contDiff_apply ℝ ℝ a

lemma faceAff_bary (m : ℕ) (i : Fin (m + 2)) (t : BarySimplex m) :
    faceAff m i (fun a => t.val a.succ) =
      fun b : Fin (m + 1) => (_root_.stdSimplex.map i.succAbove t).val b.succ := by
  funext b
  have hmap : ∀ c : Fin (m + 2),
      (_root_.stdSimplex.map i.succAbove t).val c =
        ∑ k : Fin (m + 1) with i.succAbove k = c, t.val k := by
    intro c
    change (FunOnFinite.linearMap ℝ ℝ i.succAbove t.val) c = _
    rw [FunOnFinite.linearMap_apply_apply]
  rw [hmap b.succ]
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [faceAff_zero]
    have hsum : (∑ k : Fin (m + 1) with (0 : Fin (m + 2)).succAbove k = b.succ, t.val k) = t.val b := by
      rw [Finset.sum_eq_single b]
      · intro k hk hkb
        have h1 : k.succ = b.succ := by simpa [Fin.succAbove_zero] using (Finset.mem_filter.mp hk).2
        exact (hkb (Fin.succ_injective _ h1)).elim
      · intro hb
        exact (hb (Finset.mem_filter.mpr ⟨Finset.mem_univ b, by simp⟩)).elim
    rw [hsum]
    refine Fin.cases ?_ (fun a => ?_) b
    · simp only [Fin.cons_zero]
      have ht := t.property.2
      rw [Fin.sum_univ_succ] at ht
      linarith
    · simp only [Fin.cons_succ]
  · rw [faceAff_succ]
    refine Fin.succAboveCases j ?_ (fun a => ?_) b
    · simp only [Fin.insertNth_apply_same]
      symm
      apply Finset.sum_eq_zero
      intro k hk
      have h1 := (Finset.mem_filter.mp hk).2
      exact (Fin.succAbove_ne j.succ k h1).elim
    · simp only [Fin.insertNth_apply_succAbove]
      have hsucc : j.succ.succAbove a.succ = (j.succAbove a).succ := by
        apply Fin.ext
        simp only [Fin.succAbove]
        split_ifs <;> simp only [Fin.lt_def, Fin.val_succ, Fin.val_castSucc] at * <;> omega
      rw [Finset.sum_eq_single a.succ]
      · intro k hk hka
        have h1 := (Finset.mem_filter.mp hk).2
        rw [← hsucc] at h1
        exact (hka (Fin.succAbove_right_injective h1)).elim
      · intro ha
        exact (ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsucc⟩)).elim

lemma fderiv_faceAff_zero (m : ℕ) (u : Param m) (a : Fin m) :
    fderiv ℝ (faceAff m 0) u (Pi.single a (1 : ℝ)) =
      Pi.single a.succ (1 : ℝ) - Pi.single 0 (1 : ℝ) := by
  let L : Param m →L[ℝ] Param (m + 1) :=
    ContinuousLinearMap.pi fun b =>
      Fin.cases
        (- ∑ c : Fin m, ContinuousLinearMap.proj (R := ℝ) c)
        (fun c => ContinuousLinearMap.proj (R := ℝ) c)
        b
  have haff : faceAff m 0 = fun w => Pi.single 0 (1 : ℝ) + L w := by
    funext w b
    rw [faceAff_zero]
    refine Fin.cases ?_ (fun c => ?_) b
    · simp [L, sub_eq_add_neg]
    · simp [L]
  have hhas : HasFDerivAt (faceAff m 0) L u := by
    rw [haff]
    simpa using (hasFDerivAt_const (Pi.single 0 (1 : ℝ)) u).add L.hasFDerivAt
  rw [hhas.fderiv]
  funext b
  refine Fin.cases ?_ (fun c => ?_) b
  · simp [L, Pi.single_apply]
  · simp only [L, ContinuousLinearMap.pi_apply, Fin.cases_succ, ContinuousLinearMap.proj_apply,
      Pi.sub_apply, Pi.single_apply, Fin.succ_inj, Fin.succ_ne_zero, ↓reduceIte, sub_zero]

lemma fderiv_faceAff_succ (m : ℕ) (j : Fin (m + 1)) (u : Param m) (a : Fin m) :
    fderiv ℝ (faceAff m j.succ) u (Pi.single a (1 : ℝ)) =
      Pi.single (j.succAbove a) (1 : ℝ) := by
  let L : Param m →L[ℝ] Param (m + 1) :=
    ContinuousLinearMap.pi fun b =>
      Fin.succAboveCases j
        (0 : Param m →L[ℝ] ℝ)
        (fun c => ContinuousLinearMap.proj (R := ℝ) c)
        b
  have hlin : faceAff m j.succ = fun w => L w := by
    funext w b
    rw [faceAff_succ]
    refine Fin.succAboveCases j ?_ (fun c => ?_) b
    · simp [L]
    · simp [L]
  have hhas : HasFDerivAt (faceAff m j.succ) L u := by
    rw [hlin]; exact L.hasFDerivAt
  rw [hhas.fderiv]
  funext b
  refine Fin.succAboveCases j ?_ (fun c => ?_) b
  · simp [L, (Fin.succAbove_ne j a).symm]
  · simp [L, Pi.single_apply, (Fin.succAbove_right_injective (p := j)).eq_iff]

lemma simplexPeriod_simplexFace_zero {n m : ℕ} (ω : AmbientForm (HSpace n) m)
    {s : Simplex (m + 1) (HSpace n)} (hs : IsSmoothSimplex s) :
    let g := simplexExtension s
    simplexPeriod ω (simplexFace s 0) =
      ∫ u in stdSimplex m,
        ω (g (faceAff m 0 u))
          (fun a => fderiv ℝ g (faceAff m 0 u) (Pi.single a.succ (1 : ℝ) - Pi.single 0 (1 : ℝ))) := by
  intro g
  have hg_eq : g = Classical.choose hs := by simp [g, simplexExtension, hs]
  have hspec := Classical.choose_spec hs
  have hg_cd : ∀ r : ℕ, ContDiff ℝ r g := by rw [hg_eq]; exact hspec.1
  have hgs : ∀ t : BarySimplex (m + 1), g (fun i => t.val i.succ) = s t := by rw [hg_eq]; exact hspec.2
  have hcomp_cd : ∀ r : ℕ, ContDiff ℝ r (g ∘ faceAff m 0) :=
    fun r => (hg_cd r).comp (contDiff_faceAff m 0 r)
  have hcomp_eq : ∀ t : BarySimplex m, (g ∘ faceAff m 0) (fun i => t.val i.succ) = simplexFace s 0 t := by
    intro t
    simp only [Function.comp_apply, faceAff_bary]
    exact hgs ⟨_root_.stdSimplex.map (0 : Fin (m + 2)).succAbove t, (_root_.stdSimplex.map _ t).property⟩
  rw [simplexPeriod_eq_of_extension ω hcomp_cd hcomp_eq]
  refine setIntegral_congr_fun (measurableSet_stdSimplex m) fun u _ => ?_
  have hdg : DifferentiableAt ℝ g (faceAff m 0 u) := ((hg_cd 1).differentiable one_ne_zero) _
  have hdf : DifferentiableAt ℝ (faceAff m 0) u := ((contDiff_faceAff m 0 1).differentiable one_ne_zero) _
  congr 1
  funext a
  rw [fderiv_comp u hdg hdf, ContinuousLinearMap.comp_apply, fderiv_faceAff_zero]

lemma simplexPeriod_simplexFace_succ {n m : ℕ} (ω : AmbientForm (HSpace n) m)
    {s : Simplex (m + 1) (HSpace n)} (hs : IsSmoothSimplex s) (j : Fin (m + 1)) :
    let g := simplexExtension s
    simplexPeriod ω (simplexFace s j.succ) =
      ∫ u in stdSimplex m,
        ω (g (faceAff m j.succ u))
          (fun a => fderiv ℝ g (faceAff m j.succ u) (Pi.single (j.succAbove a) (1 : ℝ))) := by
  intro g
  have hg_eq : g = Classical.choose hs := by simp [g, simplexExtension, hs]
  have hspec := Classical.choose_spec hs
  have hg_cd : ∀ r : ℕ, ContDiff ℝ r g := by rw [hg_eq]; exact hspec.1
  have hgs : ∀ t : BarySimplex (m + 1), g (fun i => t.val i.succ) = s t := by rw [hg_eq]; exact hspec.2
  have hcomp_cd : ∀ r : ℕ, ContDiff ℝ r (g ∘ faceAff m j.succ) :=
    fun r => (hg_cd r).comp (contDiff_faceAff m j.succ r)
  have hcomp_eq : ∀ t : BarySimplex m,
      (g ∘ faceAff m j.succ) (fun i => t.val i.succ) = simplexFace s j.succ t := by
    intro t
    simp only [Function.comp_apply, faceAff_bary]
    exact hgs ⟨_root_.stdSimplex.map j.succ.succAbove t, (_root_.stdSimplex.map _ t).property⟩
  rw [simplexPeriod_eq_of_extension ω hcomp_cd hcomp_eq]
  refine setIntegral_congr_fun (measurableSet_stdSimplex m) fun u _ => ?_
  have hdg : DifferentiableAt ℝ g (faceAff m j.succ u) := ((hg_cd 1).differentiable one_ne_zero) _
  have hdf : DifferentiableAt ℝ (faceAff m j.succ) u := ((contDiff_faceAff m j.succ 1).differentiable one_ne_zero) _
  congr 1
  funext a
  rw [fderiv_comp u hdg hdf, ContinuousLinearMap.comp_apply, fderiv_faceAff_succ]

/-- Moving slot `a₀` to slot `0` in an alternating map multiplies by `(-1) ^ a₀.val`. -/
lemma alternating_update_zero_eq_removeNth {m : ℕ}
    (α : AlternatingMap ℝ (Param (m + 1)) ℂ (Fin m)) (a₀ : Fin m) :
    let e : Fin (m + 1) → Param (m + 1) := fun l => Pi.single l (1 : ℝ)
    α (Function.update (fun a : Fin m => e a.succ) a₀ (e 0)) =
      (-1 : ℝ) ^ a₀.val • α (a₀.succ.removeNth e) := by
  intro e
  have hm : 0 < m := Nat.pos_of_ne_zero (fun h => by subst h; exact Fin.elim0 a₀)
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  let σ : Equiv.Perm (Fin m) := Fin.cycleRange a₀
  have hcomp : Function.update (fun a : Fin m => e a.succ) a₀ (e 0) =
      (a₀.succ.removeNth e) ∘ σ := by
    funext i
    simp only [Function.comp_apply, Fin.removeNth, σ]
    by_cases hi : i = a₀
    · subst hi
      rw [Function.update_self, Fin.cycleRange_self]
      congr 1
    · rw [Function.update_of_ne hi]
      by_cases hlt : i < a₀
      · have hval : (Fin.cycleRange a₀ i).val = i.val + 1 := Fin.coe_cycleRange_of_lt hlt
        congr 1
        apply Fin.ext
        simp only [Fin.succAbove]
        have h1 : ((Fin.cycleRange a₀ i).castSucc : Fin (m + 1)) < a₀.succ := by
          simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ, hval]
          have : i.val < a₀.val := hlt
          omega
        rw [if_pos h1]
        simp [hval]
      · have hgt : a₀ < i := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hi)
        have hc : Fin.cycleRange a₀ i = i := Fin.cycleRange_of_gt hgt
        rw [hc]
        congr 1
        apply Fin.ext
        simp only [Fin.succAbove]
        have h1 : ¬ (i.castSucc : Fin (m + 1)) < a₀.succ := by
          simp only [not_lt, Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_succ]
          have : a₀.val < i.val := hgt
          omega
        rw [if_neg h1]
  rw [hcomp, α.map_perm, Fin.sign_cycleRange]
  simp [Units.smul_def, zsmul_eq_mul, Complex.real_smul]

/-- Exact alternating expansion of the diagonal face `(e₁ - e₀, ..., eₘ - e₀)`. -/
theorem alternating_diag_face {m : ℕ}
    (α : AlternatingMap ℝ (Param (m + 1)) ℂ (Fin m)) :
    α (fun a : Fin m => (Pi.single a.succ (1 : ℝ) : Param (m + 1)) - Pi.single 0 (1 : ℝ)) =
      ∑ j : Fin (m + 1), (-1 : ℝ) ^ j.val •
        α (j.removeNth (fun l : Fin (m + 1) => (Pi.single l (1 : ℝ) : Param (m + 1)))) := by
  let e : Fin (m + 1) → Param (m + 1) := fun l => Pi.single l (1 : ℝ)
  let v : ℕ → Fin m → Param (m + 1) :=
    fun k a => if a.val < k then e a.succ - e 0 else e a.succ
  have hclear : ∀ (a₀ : Fin m) (t : ℕ), t ≤ a₀.val →
      α (Function.update (v t) a₀ (e 0)) =
        α (Function.update (fun a : Fin m => e a.succ) a₀ (e 0)) := by
    intro a₀ t
    induction t with
    | zero =>
      intro _
      congr 1
    | succ t ih =>
      intro ht
      let b : Fin m := ⟨t, by omega⟩
      have hba : b ≠ a₀ := fun h => by have := congrArg Fin.val h; dsimp [b] at this; omega
      have hupd : Function.update (v (t + 1)) a₀ (e 0) =
          Function.update (Function.update (v t) a₀ (e 0)) b (e b.succ - e 0) := by
        funext a
        by_cases ha : a = b
        · subst ha
          rw [Function.update_self, Function.update_of_ne hba]
          simp [v, b]
        · rw [Function.update_of_ne ha]
          by_cases ha0 : a = a₀
          · subst ha0; simp
          · rw [Function.update_of_ne ha0, Function.update_of_ne ha0]
            have hne : a.val ≠ t := fun h => ha (Fin.ext h)
            simp only [v]
            split_ifs <;> first | rfl | omega
      rw [hupd, α.map_update_sub]
      have hzero : α (Function.update (Function.update (v t) a₀ (e 0)) b (e 0)) = 0 := by
        refine α.map_eq_zero_of_eq _ (i := b) (j := a₀) ?_ hba
        rw [Function.update_self, Function.update_of_ne hba.symm, Function.update_self]
      rw [hzero, sub_zero]
      have hupd2 : Function.update (Function.update (v t) a₀ (e 0)) b (e b.succ) =
          Function.update (v t) a₀ (e 0) := by
        funext a
        by_cases ha : a = b
        · subst ha
          rw [Function.update_self, Function.update_of_ne hba]
          simp [v, b]
        · rw [Function.update_of_ne ha]
      rw [hupd2]
      exact ih (by omega)
  have hind : ∀ k : ℕ, k ≤ m →
      α (v k) = α ((0 : Fin (m + 1)).removeNth e) +
        ∑ a : Fin m with a.val < k, (-1 : ℝ) ^ (a.val + 1) • α (a.succ.removeNth e) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty, add_zero]
      congr 1
    | succ k ih =>
      intro hk
      let a₀ : Fin m := ⟨k, by omega⟩
      have hstep : v (k + 1) = Function.update (v k) a₀ (e a₀.succ - e 0) := by
        funext a
        by_cases ha : a = a₀
        · subst ha; simp [v, a₀]
        · rw [Function.update_of_ne ha]
          have hne : a.val ≠ k := fun h => ha (Fin.ext h)
          simp only [v]
          split_ifs <;> first | rfl | omega
      have hupd_same : Function.update (v k) a₀ (e a₀.succ) = v k := by
        funext a
        by_cases ha : a = a₀
        · subst ha; simp [v, a₀]
        · rw [Function.update_of_ne ha]
      rw [hstep, α.map_update_sub, hupd_same, hclear a₀ k le_rfl,
        alternating_update_zero_eq_removeNth, ih (by omega)]
      have hfilt : (Finset.univ.filter fun a : Fin m => a.val < k + 1) =
          insert a₀ (Finset.univ.filter fun a : Fin m => a.val < k) := by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, a₀]
        omega
      have hnotin : a₀ ∉ (Finset.univ.filter fun a : Fin m => a.val < k) := by
        simp [a₀]
      rw [hfilt, Finset.sum_insert hnotin, pow_succ, mul_neg_one, neg_smul]
      abel
  have hfull := hind m le_rfl
  have hv_full : v m = fun a : Fin m => e a.succ - e 0 := by
    funext a; simp [v, a.isLt]
  have hfilt_full : (Finset.univ.filter fun a : Fin m => a.val < m) = Finset.univ := by
    ext a; simp
  rw [hv_full, hfilt_full] at hfull
  rw [hfull, Fin.sum_univ_succ]
  simp [e]

/-- Volume-preserving involution of `Param m` (for `m ≥ 1`) swapping `u 0` with `1 - ∑ u`. -/
def simplexInvLinear (m : ℕ) (hm : 0 < m) : Param m →ₗ[ℝ] Param m where
  toFun u a := if a = ⟨0, hm⟩ then -(∑ b : Fin m, u b) else u a
  map_add' u w := by
    funext a
    by_cases h : a = ⟨0, hm⟩
    · simp only [Pi.add_apply, h, ↓reduceIte, Finset.sum_add_distrib]
      ring
    · simp only [Pi.add_apply, h, ↓reduceIte]
  map_smul' r u := by
    funext a
    by_cases h : a = ⟨0, hm⟩
    · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, h, ↓reduceIte, ← Finset.mul_sum,
        mul_neg]
    · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, h, ↓reduceIte]

lemma simplexInvLinear_involutive (m : ℕ) (hm : 0 < m) :
    (simplexInvLinear m hm).comp (simplexInvLinear m hm) = LinearMap.id := by
  refine LinearMap.ext fun u => funext fun a => ?_
  change simplexInvLinear m hm (simplexInvLinear m hm u) a = u a
  simp only [simplexInvLinear, LinearMap.coe_mk, AddHom.coe_mk]
  let z : Fin m := ⟨0, hm⟩
  have hsum : (∑ b : Fin m, if b = z then -(∑ c : Fin m, u c) else u b) = -u z := by
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun b : Fin m => if b = z then -(∑ c : Fin m, u c) else u b) (Finset.mem_univ z)
    rw [← hsplit, if_pos rfl]
    have herase : ∑ b ∈ Finset.univ.erase z,
        (if b = z then -(∑ c : Fin m, u c) else u b) = ∑ b ∈ Finset.univ.erase z, u b := by
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [if_neg (Finset.ne_of_mem_erase hb)]
    rw [herase]
    have htot := Finset.add_sum_erase Finset.univ u (Finset.mem_univ z)
    linarith
  by_cases h : a = z
  · subst h; simp only [z, ↓reduceIte]; rw [hsum, neg_neg]
  · simp only [z, h, ↓reduceIte]

lemma measurePreserving_of_linear_abs_det_one {m : ℕ} (L : Param m →ₗ[ℝ] Param m)
    (habs : |LinearMap.det L| = 1) :
    MeasurePreserving L volume volume := by
  have hne : LinearMap.det L ≠ 0 := by
    intro h0; rw [h0, abs_zero] at habs; exact zero_ne_one habs
  have hmeas : Measurable L := L.continuous_of_finiteDimensional.measurable
  refine ⟨hmeas, ?_⟩
  ext s hs
  rw [Measure.map_apply hmeas hs, Measure.addHaar_preimage_linearMap volume hne s,
    abs_inv, habs, inv_one, ENNReal.ofReal_one, one_mul]

lemma measurePreserving_simplexInvLinear (m : ℕ) (hm : 0 < m) :
    MeasurePreserving (simplexInvLinear m hm) volume volume := by
  let L := simplexInvLinear m hm
  have hsq : (LinearMap.det L) ^ 2 = 1 := by
    rw [sq, ← LinearMap.det_comp, simplexInvLinear_involutive m hm, LinearMap.det_id]
  have habs : |LinearMap.det L| = 1 := by
    rcases sq_eq_one_iff.mp hsq with h | h <;> simp [h]
  exact measurePreserving_of_linear_abs_det_one L habs

/-- Coordinate permutation on `Param m` as a linear map. -/
def coordPermLinear {m : ℕ} (σ : Equiv.Perm (Fin m)) : Param m →ₗ[ℝ] Param m where
  toFun u a := u (σ a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma linearMap_det_pow {m : ℕ} (L : Param m →ₗ[ℝ] Param m) (k : ℕ) :
    LinearMap.det (L ^ k) = (LinearMap.det L) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, Module.End.mul_eq_comp, LinearMap.det_comp, ih]

lemma measurePreserving_coordPermLinear {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    MeasurePreserving (coordPermLinear σ) volume volume := by
  let L := coordPermLinear σ
  have hpow : ∀ k : ℕ, L ^ k = coordPermLinear (σ ^ k) := by
    intro k
    induction k with
    | zero => exact LinearMap.ext fun _ => funext fun _ => rfl
    | succ k ih =>
      rw [pow_succ', ih, pow_succ]
      refine LinearMap.ext fun u => funext fun a => ?_
      change u ((σ ^ k) (σ a)) = u ((σ ^ k * σ) a)
      rfl
  let k : ℕ := orderOf σ
  have hk_pos : 0 < k := orderOf_pos σ
  have hLk : L ^ k = 1 := by
    rw [hpow, pow_orderOf_eq_one]
    exact LinearMap.ext fun _ => funext fun _ => rfl
  have hdet_pow : (LinearMap.det L) ^ k = 1 := by
    rw [← linearMap_det_pow, hLk]
    exact LinearMap.det_id
  have habs_pow : |LinearMap.det L| ^ k = 1 := by
    rw [← abs_pow, hdet_pow, abs_one]
  have habs : |LinearMap.det L| = 1 := by
    have hnn : 0 ≤ |LinearMap.det L| := abs_nonneg _
    exact (pow_left_inj₀ hnn zero_le_one hk_pos.ne').mp (by simpa [one_pow] using habs_pow)
  exact measurePreserving_of_linear_abs_det_one L habs

/-- Volume-preserving reparameterization of the diagonal face for any `j : Fin (m + 1)`. -/
theorem simplex_diag_integral_eq {m : ℕ} (j : Fin (m + 1)) (F : Param (m + 1) → ℂ) :
    ∫ u in S_wp_hodge_conjecture.stdSimplex m, F (j.insertNth (1 - ∑ a, u a) u) =
      ∫ u in S_wp_hodge_conjecture.stdSimplex m, F (Fin.cons (1 - ∑ a, u a) u) := by
  refine Fin.cases ?_ (fun r => ?_) j
  · refine setIntegral_congr_fun (measurableSet_stdSimplex m) fun u _ => ?_
    congr 1; funext b
    refine Fin.cases ?_ (fun a => ?_) b <;> simp
  · have hm : 0 < m := Nat.pos_of_ne_zero (fun h => by subst h; exact Fin.elim0 r)
    have : NeZero m := ⟨Nat.ne_of_gt hm⟩
    let z : Fin m := ⟨0, hm⟩
    let σ : Equiv.Perm (Fin m) := (Fin.cycleRange r).symm
    let P : Param m → Param m := coordPermLinear σ
    have hP_apply : ∀ (u : Param m) (a : Fin m), P u a = u (σ a) := fun _ _ => rfl
    have hP_mp : MeasurePreserving P volume volume := measurePreserving_coordPermLinear σ
    have hP_sum : ∀ u : Param m, ∑ a : Fin m, P u a = ∑ a : Fin m, u a := fun u => by
      simp_rw [hP_apply]
      exact Equiv.sum_comp σ u
    let L := simplexInvLinear m hm
    let T : Param m → Param m := (fun x : Param m => Pi.single z (1 : ℝ) + x) ∘ L
    have hT_mp : MeasurePreserving T volume volume :=
      (measurePreserving_add_left volume (Pi.single z (1 : ℝ))).comp
        (measurePreserving_simplexInvLinear m hm)
    have hT_eq : ∀ w : Param m, T w = Function.update w z (1 - ∑ a : Fin m, w a) := by
      intro w; funext a
      by_cases ha : a = z
      · subst ha
        simp only [T, Function.comp_apply, L, simplexInvLinear, LinearMap.coe_mk, AddHom.coe_mk,
          Pi.add_apply, Pi.single_eq_same, z, ↓reduceIte, Function.update_self, sub_eq_add_neg]
      · simp only [T, Function.comp_apply, L, simplexInvLinear, LinearMap.coe_mk, AddHom.coe_mk,
          Pi.add_apply, Pi.single_eq_of_ne ha, zero_add, z, ha, ↓reduceIte, Function.update_of_ne ha]
    have hT_invol : Function.Involutive T := by
      intro w; funext a
      have hsumT : ∑ b : Fin m, T w b = 1 - w z := by
        rw [hT_eq]
        have h1 := Finset.add_sum_erase Finset.univ
          (Function.update w z (1 - ∑ b : Fin m, w b)) (Finset.mem_univ z)
        rw [← h1, Function.update_self]
        have h2 : ∑ b ∈ Finset.univ.erase z, Function.update w z (1 - ∑ c, w c) b =
            ∑ b ∈ Finset.univ.erase z, w b :=
          Finset.sum_congr rfl fun b hb => Function.update_of_ne (Finset.ne_of_mem_erase hb) _ _
        rw [h2]
        have h3 := Finset.add_sum_erase Finset.univ w (Finset.mem_univ z)
        linarith
      rw [hT_eq, hsumT, hT_eq]
      by_cases ha : a = z
      · subst ha; simp
      · simp [ha]
    let φ : Param m → Param m := T ∘ P
    have hφ_mp : MeasurePreserving φ volume volume := hT_mp.comp hP_mp
    have hφ_emb : MeasurableEmbedding φ := by
      have hT_cont : Continuous T := continuous_const.add L.continuous_of_finiteDimensional
      have hT_emb : MeasurableEmbedding T :=
        (Homeomorph.mk ⟨T, T, hT_invol, hT_invol⟩ hT_cont hT_cont).toMeasurableEquiv.measurableEmbedding
      have hP_emb : MeasurableEmbedding P :=
        (Homeomorph.mk ⟨P, coordPermLinear σ.symm,
          fun u => by funext a; simp [P, coordPermLinear],
          fun u => by funext a; simp [P, coordPermLinear]⟩
          (coordPermLinear σ).continuous_of_finiteDimensional
          (coordPermLinear σ.symm).continuous_of_finiteDimensional).toMeasurableEquiv.measurableEmbedding
      exact hT_emb.comp hP_emb
    have hφ_pre : φ ⁻¹' (S_wp_hodge_conjecture.stdSimplex m) = S_wp_hodge_conjecture.stdSimplex m := by
      ext u
      simp only [Set.mem_preimage, S_wp_hodge_conjecture.stdSimplex, Set.mem_ofPred_eq,
        φ, Function.comp_apply, hT_eq]
      have hsum_TP : ∑ a : Fin m, Function.update (P u) z (1 - ∑ b, P u b) a = 1 - P u z := by
        have h1 := Finset.add_sum_erase Finset.univ
          (Function.update (P u) z (1 - ∑ b, P u b)) (Finset.mem_univ z)
        rw [← h1, Function.update_self]
        have h2 : ∑ b ∈ Finset.univ.erase z, Function.update (P u) z (1 - ∑ c, P u c) b =
            ∑ b ∈ Finset.univ.erase z, P u b :=
          Finset.sum_congr rfl fun b hb => Function.update_of_ne (Finset.ne_of_mem_erase hb) _ _
        rw [h2]
        have h3 := Finset.add_sum_erase Finset.univ (P u) (Finset.mem_univ z)
        linarith
      rw [hsum_TP, hP_sum]
      constructor
      · rintro ⟨hall, hle⟩
        refine ⟨fun a => ?_, ?_⟩
        · by_cases ha : σ.symm a = z
          · have h1 : u a = P u z := by rw [hP_apply, ← ha, Equiv.apply_symm_apply]
            linarith
          · have h1 := hall (σ.symm a)
            rw [Function.update_of_ne ha, hP_apply, Equiv.apply_symm_apply] at h1
            exact h1
        · have h0 := hall z
          rw [Function.update_self] at h0
          linarith
      · rintro ⟨hall, hle⟩
        refine ⟨fun a => ?_, ?_⟩
        · by_cases ha : a = z
          · subst ha; rw [Function.update_self]; linarith
          · rw [Function.update_of_ne ha, hP_apply]; exact hall (σ a)
        · rw [hP_apply]; linarith [hall (σ z)]
    have hφ_pt : ∀ u : Param m,
        r.succ.insertNth (α := fun _ => ℝ) (1 - ∑ a : Fin m, φ u a) (φ u) =
          Fin.cons (α := fun _ => ℝ) (1 - ∑ a : Fin m, u a) u := by
      intro u
      have hPz : P u z = u r := by
        rw [hP_apply]
        change u ((Fin.cycleRange r).symm ⟨0, hm⟩) = u r
        have hcr : Fin.cycleRange r r = ⟨0, hm⟩ := Fin.cycleRange_self r
        rw [← hcr, Equiv.symm_apply_apply]
      have hsumφ : ∑ a : Fin m, φ u a = 1 - u r := by
        simp only [φ, Function.comp_apply, hT_eq]
        have h1 := Finset.add_sum_erase Finset.univ
          (Function.update (P u) z (1 - ∑ b, P u b)) (Finset.mem_univ z)
        rw [← h1, Function.update_self]
        have h2 : ∑ b ∈ Finset.univ.erase z, Function.update (P u) z (1 - ∑ c, P u c) b =
            ∑ b ∈ Finset.univ.erase z, P u b :=
          Finset.sum_congr rfl fun b hb => Function.update_of_ne (Finset.ne_of_mem_erase hb) _ _
        rw [h2]
        have h3 := Finset.add_sum_erase Finset.univ (P u) (Finset.mem_univ z)
        linarith
      funext b
      refine Fin.succAboveCases r.succ ?_ (fun a => ?_) b
      · simp only [Fin.insertNth_apply_same, Fin.cons_succ, hsumφ]
        ring
      · simp only [Fin.insertNth_apply_succAbove]
        by_cases ha : a = z
        · subst ha
          have hsa : r.succ.succAbove z = 0 := by
            apply Fin.ext; simp [Fin.succAbove, z]
          rw [hsa, Fin.cons_zero]
          simp [φ, hT_eq, hP_sum]
        · have hpos : 0 < a.val := Nat.pos_of_ne_zero fun h0 => ha (Fin.ext h0)
          simp only [φ, Function.comp_apply, hT_eq, Function.update_of_ne ha, hP_apply]
          by_cases hle : a ≤ r
          · let a' : Fin m := ⟨a.val - 1, by omega⟩
            have hlt : a' < r := by
              change a.val - 1 < r.val; have : a.val ≤ r.val := hle; omega
            have hcr : Fin.cycleRange r a' = a := by
              apply Fin.ext
              rw [Fin.coe_cycleRange_of_lt hlt]
              dsimp [a']; omega
            have hσ : σ a = a' := by
              change (Fin.cycleRange r).symm a = a'
              rw [← hcr, Equiv.symm_apply_apply]
            have hsa : r.succ.succAbove a = a'.succ := by
              apply Fin.ext
              simp only [Fin.succAbove]
              have hlt2 : (a.castSucc : Fin (m + 1)) < r.succ := by
                simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
                have : a.val ≤ r.val := hle; omega
              rw [if_pos hlt2]
              simp [a']; omega
            rw [hσ, hsa, Fin.cons_succ]
          · have hgt : r < a := not_le.mp hle
            have hcr : Fin.cycleRange r a = a := Fin.cycleRange_of_gt hgt
            have hσ : σ a = a := by
              change (Fin.cycleRange r).symm a = a
              exact (Equiv.symm_apply_eq _).mpr hcr.symm
            have hsa : r.succ.succAbove a = a.succ := by
              apply Fin.ext
              simp only [Fin.succAbove]
              have hlt2 : ¬ (a.castSucc : Fin (m + 1)) < r.succ := by
                simp only [not_lt, Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_succ]
                have : r.val < a.val := hgt; omega
              rw [if_neg hlt2]
            rw [hσ, hsa, Fin.cons_succ]
    have hchange := hφ_mp.setIntegral_preimage_emb hφ_emb
      (fun w => F (r.succ.insertNth (1 - ∑ a : Fin m, w a) w)) (S_wp_hodge_conjecture.stdSimplex m)
    rw [hφ_pre] at hchange
    rw [← hchange]
    refine setIntegral_congr_fun (measurableSet_stdSimplex m) fun u _ => ?_
    exact congrArg F (hφ_pt u)

/-- 1D Fubini + Fundamental Theorem of Calculus on `stdSimplex (m + 1)` along coordinate `j`. -/
theorem fubini_ftc_stdSimplex {m : ℕ} (j : Fin (m + 1)) {F : Param (m + 1) → ℂ}
    (hF_diff : Differentiable ℝ F)
    (hF_cont_deriv : Continuous (fun t : Param (m + 1) => fderiv ℝ F t (Pi.single j (1 : ℝ)))) :
    ∫ t in S_wp_hodge_conjecture.stdSimplex (m + 1), fderiv ℝ F t (Pi.single j (1 : ℝ)) =
      (∫ u in S_wp_hodge_conjecture.stdSimplex m, F (j.insertNth (1 - ∑ a, u a) u)) -
      (∫ u in S_wp_hodge_conjecture.stdSimplex m, F (j.insertNth 0 u)) := by
  let e : Param (m + 1) ≃ᵐ ℝ × Param m := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) j
  have he_mp : MeasurePreserving e.symm volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) j).symm
  have he_symm_apply : ∀ (p : ℝ × Param m), e.symm p = j.insertNth (α := fun _ => ℝ) p.1 p.2 := fun _ => rfl
  let S : Set (ℝ × Param m) := e.symm ⁻¹' S_wp_hodge_conjecture.stdSimplex (m + 1)
  have hS_iff : ∀ p : ℝ × Param m, p ∈ S ↔
      p.2 ∈ S_wp_hodge_conjecture.stdSimplex m ∧ p.1 ∈ Set.Icc (0 : ℝ) (1 - ∑ a : Fin m, p.2 a) := by
    intro ⟨s, u⟩
    change (∀ b, 0 ≤ j.insertNth (α := fun _ => ℝ) s u b) ∧
        ∑ b, j.insertNth (α := fun _ => ℝ) s u b ≤ 1 ↔
      ((∀ a, 0 ≤ u a) ∧ ∑ a, u a ≤ 1) ∧ 0 ≤ s ∧ s ≤ 1 - ∑ a, u a
    have hsum : ∑ b : Fin (m + 1), j.insertNth (α := fun _ => ℝ) s u b = s + ∑ a : Fin m, u a := by
      rw [Fin.sum_univ_succAbove _ j, Fin.insertNth_apply_same]
      simp [Fin.insertNth_apply_succAbove]
    rw [hsum]
    constructor
    · rintro ⟨hall, hle⟩
      have hs0 : 0 ≤ s := by simpa using hall j
      have hu0 : ∀ a : Fin m, 0 ≤ u a := fun a => by simpa using hall (j.succAbove a)
      exact ⟨⟨hu0, by linarith⟩, hs0, by linarith⟩
    · rintro ⟨⟨hu0, _⟩, hs0, hs1⟩
      refine ⟨fun b => ?_, by linarith⟩
      refine Fin.succAboveCases j ?_ (fun a => ?_) b
      · simpa using hs0
      · simpa using hu0 a
  have hpull :
      ∫ t in S_wp_hodge_conjecture.stdSimplex (m + 1), fderiv ℝ F t (Pi.single j (1 : ℝ)) =
        ∫ p in S, fderiv ℝ F (j.insertNth (α := fun _ => ℝ) p.1 p.2) (Pi.single j (1 : ℝ)) := by
    rw [← he_mp.setIntegral_preimage_emb e.symm.measurableEmbedding
      (fun t => fderiv ℝ F t (Pi.single j (1 : ℝ))) (S_wp_hodge_conjecture.stdSimplex (m + 1))]
    rfl
  rw [hpull]
  have hcont_e_symm : Continuous e.symm := by
    rw [continuous_pi_iff]
    intro b
    refine Fin.succAboveCases j ?_ (fun a => ?_) b
    · simpa [he_symm_apply] using continuous_fst
    · change Continuous (fun p : ℝ × Param m => j.insertNth (α := fun _ => ℝ) p.1 p.2 (j.succAbove a))
      simp only [Fin.insertNth_apply_succAbove]
      exact (continuous_apply a).comp continuous_snd
  have hcont_e : Continuous e :=
    (continuous_apply j).prodMk (continuous_pi fun a => continuous_apply (j.succAbove a))
  let hhomeo : Homeomorph (Param (m + 1)) (ℝ × Param m) :=
    Homeomorph.mk e.toEquiv hcont_e hcont_e_symm
  have hS_compact : IsCompact S := by
    have hpre : S = hhomeo.symm ⁻¹' S_wp_hodge_conjecture.stdSimplex (m + 1) := rfl
    rw [hpre]
    exact hhomeo.symm.isClosedEmbedding.isCompact_preimage (isCompact_stdSimplex (m + 1))
  have hint_S : IntegrableOn (fun p : ℝ × Param m =>
      fderiv ℝ F (j.insertNth (α := fun _ => ℝ) p.1 p.2) (Pi.single j (1 : ℝ))) S volume :=
    (hF_cont_deriv.comp hcont_e_symm).continuousOn.integrableOn_compact hS_compact
  rw [← integral_indicator hS_compact.isClosed.measurableSet]
  have hint_ind : Integrable (S.indicator fun p : ℝ × Param m =>
      fderiv ℝ F (j.insertNth (α := fun _ => ℝ) p.1 p.2) (Pi.single j (1 : ℝ))) (volume.prod volume) := by
    rwa [integrable_indicator_iff hS_compact.isClosed.measurableSet]
  rw [show (volume : Measure (ℝ × Param m)) = volume.prod volume from rfl]
  rw [integral_prod_symm _ hint_ind]
  have hinner : ∀ u : Param m,
      ∫ s : ℝ, S.indicator (fun p : ℝ × Param m =>
        fderiv ℝ F (j.insertNth (α := fun _ => ℝ) p.1 p.2) (Pi.single j (1 : ℝ))) (s, u) =
      (S_wp_hodge_conjecture.stdSimplex m).indicator
        (fun u => F (j.insertNth (α := fun _ => ℝ) (1 - ∑ a, u a) u) -
          F (j.insertNth (α := fun _ => ℝ) 0 u)) u := by
    intro u
    by_cases hu : u ∈ S_wp_hodge_conjecture.stdSimplex m
    · rw [Set.indicator_of_mem hu]
      have hslice : (fun s : ℝ => S.indicator (fun p : ℝ × Param m =>
          fderiv ℝ F (j.insertNth (α := fun _ => ℝ) p.1 p.2) (Pi.single j (1 : ℝ))) (s, u)) =
          (Set.Icc (0 : ℝ) (1 - ∑ a : Fin m, u a)).indicator
            (fun s : ℝ => fderiv ℝ F (j.insertNth (α := fun _ => ℝ) s u) (Pi.single j (1 : ℝ))) := by
        funext s
        by_cases hs : s ∈ Set.Icc (0 : ℝ) (1 - ∑ a : Fin m, u a)
        · have hmem : (s, u) ∈ S := (hS_iff (s, u)).mpr ⟨hu, hs⟩
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hs]
        · have hmem : (s, u) ∉ S := fun h => hs ((hS_iff (s, u)).mp h).2
          rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hs]
      rw [hslice, integral_indicator measurableSet_Icc]
      have hle : (0 : ℝ) ≤ 1 - ∑ a : Fin m, u a := by linarith [hu.2]
      have hftc :
          ∫ s in (0 : ℝ)..(1 - ∑ a : Fin m, u a),
            fderiv ℝ F (j.insertNth (α := fun _ => ℝ) s u) (Pi.single j (1 : ℝ)) =
          F (j.insertNth (α := fun _ => ℝ) (1 - ∑ a : Fin m, u a) u) -
            F (j.insertNth (α := fun _ => ℝ) 0 u) := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun s => F (j.insertNth (α := fun _ => ℝ) s u)) ?_ ?_
        · intro s _
          have hlin : HasDerivAt (fun r : ℝ => j.insertNth (α := fun _ => ℝ) r u)
              (Pi.single j (1 : ℝ) : Param (m + 1)) s := by
            rw [hasDerivAt_iff_hasFDerivAt]
            let L : ℝ →L[ℝ] Param (m + 1) :=
              ContinuousLinearMap.toSpanSingleton ℝ (Pi.single j (1 : ℝ) : Param (m + 1))
            have hfun : (fun r : ℝ => j.insertNth (α := fun _ => ℝ) r u) =
                fun r => j.insertNth (α := fun _ => ℝ) 0 u + L r := by
              funext r b
              refine Fin.succAboveCases j ?_ (fun a => ?_) b
              · simp [L]
              · simp [L]
            rw [hfun]
            simpa using (hasFDerivAt_const (j.insertNth (α := fun _ => ℝ) (0 : ℝ) u) s).add L.hasFDerivAt
          exact ((hF_diff _).hasFDerivAt).comp_hasDerivAt s hlin
        · exact (hF_cont_deriv.comp (hcont_e_symm.comp (continuous_id.prodMk continuous_const))).intervalIntegrable _ _
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle, hftc]
    · rw [Set.indicator_of_notMem hu]
      have hzero : (fun s : ℝ => S.indicator (fun p : ℝ × Param m =>
          fderiv ℝ F (j.insertNth (α := fun _ => ℝ) p.1 p.2) (Pi.single j (1 : ℝ))) (s, u)) = 0 := by
        funext s
        have hmem : (s, u) ∉ S := fun h => hu ((hS_iff (s, u)).mp h).1
        rw [Set.indicator_of_notMem hmem]; rfl
      rw [hzero]; simp
  simp_rw [hinner]
  rw [integral_indicator (measurableSet_stdSimplex m)]
  have hc1 : Continuous (fun u : Param m => F (j.insertNth (α := fun _ => ℝ) (1 - ∑ a, u a) u)) :=
    hF_diff.continuous.comp (hcont_e_symm.comp
      ((continuous_const.sub (continuous_finsetSum _ fun a _ => continuous_apply a)).prodMk continuous_id))
  have hc2 : Continuous (fun u : Param m => F (j.insertNth (α := fun _ => ℝ) 0 u)) :=
    hF_diff.continuous.comp (hcont_e_symm.comp (continuous_const.prodMk continuous_id))
  exact integral_sub
    (hc1.continuousOn.integrableOn_compact (isCompact_stdSimplex m))
    (hc2.continuousOn.integrableOn_compact (isCompact_stdSimplex m))

/-- Regularity helper for evaluating the pullback of a smooth ambient form on a fixed vector tuple. -/
lemma pullback_eval_diff_and_cont_fderiv {n m : ℕ}
    (ω : AmbientForm (HSpace n) m) (hω : ∀ r : ℕ, ContDiff ℝ r ω)
    (g : Param (m + 1) → HSpace n) (hg : ∀ r : ℕ, ContDiff ℝ r g)
    (v : Fin m → Param (m + 1)) (w : Param (m + 1)) :
    let η : Param (m + 1) → (Param (m + 1)) [⋀^Fin m]→L[ℝ] ℂ :=
      fun t => (ω (g t)).compContinuousLinearMap (fderiv ℝ g t)
    Differentiable ℝ η ∧
    Differentiable ℝ (fun t => η t v) ∧
    Continuous (fun t => fderiv ℝ (fun x => η x v) t w) := by
  intro η
  have hωg_diff : Differentiable ℝ (fun t => ω (g t)) :=
    ((hω 1).comp (hg 1)).differentiable one_ne_zero
  have hdg_diff : Differentiable ℝ (fderiv ℝ g) :=
    ((hg 2).fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiable one_ne_zero
  have hη_diff : Differentiable ℝ η := fun t =>
    (hωg_diff t).continuousAlternatingMapCompContinuousLinearMap (hdg_diff t)
  have hηv_diff : Differentiable ℝ (fun t => η t v) := fun t =>
    ((ContinuousAlternatingMap.apply ℝ (Param (m + 1)) ℂ v).differentiableAt).comp t (hη_diff t)
  refine ⟨hη_diff, hηv_diff, ?_⟩
  have hformula : ∀ t : Param (m + 1),
      fderiv ℝ (fun x => η x v) t w =
        (fderiv ℝ (fun x => ω (g x)) t w) (fun a => fderiv ℝ g t (v a)) +
        ∑ a : Fin m, (ω (g t)) (Function.update (fun b => fderiv ℝ g t (v b)) a
          ((fderiv ℝ (fderiv ℝ g) t w) (v a))) := by
    intro t
    have h1 := fderiv_comp t
      ((ContinuousAlternatingMap.apply ℝ (Param (m + 1)) ℂ v).differentiableAt) (hη_diff t)
    have h1w := congrArg (fun f : Param (m + 1) →L[ℝ] ℂ => f w) h1
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.fderiv] at h1w
    change fderiv ℝ (fun x => η x v) t w = (fderiv ℝ η t w) v at h1w
    rw [h1w, fderiv_continuousAlternatingMapCompContinuousLinearMap (hωg_diff t) (hdg_diff t)]
    simp only [FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.compContinuousLinearMapCLM_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.fderivCompContinuousLinearMap_apply]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1; funext b
    by_cases hb : b = a <;> simp [hb]
  simp_rw [hformula]
  have hc_ωg : Continuous (fun t => ω (g t)) := ((hω 1).comp (hg 1)).continuous
  have hc_fωg : Continuous (fun t => fderiv ℝ (fun x => ω (g x)) t w) :=
    ((((hω 2).comp (hg 2)).continuous_fderiv (by norm_num)).clm_apply continuous_const)
  have hc_dg : Continuous (fun t => fderiv ℝ g t) := (hg 2).continuous_fderiv (by norm_num)
  have hc_ddg : Continuous (fun t => fderiv ℝ (fderiv ℝ g) t w) :=
    (((hg 3).fderiv_right (m := (2 : ℕ)) (by norm_num)).continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hc_vec : ∀ a : Fin m, Continuous (fun t => fderiv ℝ g t (v a)) :=
    fun a => hc_dg.clm_apply continuous_const
  have hc_eval : ∀ (F : Param (m + 1) → (HSpace n) [⋀^Fin m]→L[ℝ] ℂ)
      (U : Param (m + 1) → Fin m → HSpace n),
      Continuous F → Continuous U → Continuous (fun t => F t (U t)) := by
    intro F U hF hU
    rw [continuous_iff_continuousAt]
    intro t₀
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have hsplit : ∀ t, F t (U t) - F t₀ (U t₀) =
        (F t - F t₀) (U t) + (F t₀ (U t) - F t₀ (U t₀)) := fun t => by
      simp [ContinuousAlternatingMap.sub_apply]
    have h1 : Filter.Tendsto (fun t => ‖(F t - F t₀) (U t)‖) (nhds t₀) (nhds 0) := by
      refine squeeze_zero (fun _ => norm_nonneg _)
        (fun t => (F t - F t₀).le_opNorm (U t)) ?_
      have hFn : Filter.Tendsto (fun t => ‖F t - F t₀‖) (nhds t₀) (nhds 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp (hF.continuousAt)
      have hUn : Filter.Tendsto (fun t => ∏ i : Fin m, ‖U t i‖) (nhds t₀)
          (nhds (∏ i : Fin m, ‖U t₀ i‖)) :=
        (continuous_finsetProd _ fun i _ => ((continuous_apply i).comp hU).norm).continuousAt
      simpa using hFn.mul hUn
    have h2 : Filter.Tendsto (fun t => ‖F t₀ (U t) - F t₀ (U t₀)‖) (nhds t₀) (nhds 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp ((F t₀).cont.continuousAt.comp hU.continuousAt)
    refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) (by simpa using h1.add h2)
    rw [hsplit t]
    exact norm_add_le _ _
  refine (hc_eval _ _ hc_fωg (continuous_pi hc_vec)).add ?_
  refine continuous_finsetSum _ fun a _ => ?_
  refine hc_eval _ _ hc_ωg ?_
  refine continuous_pi fun b => ?_
  by_cases hb : b = a
  · subst hb
    simp only [Function.update_self]
    exact hc_ddg.clm_apply continuous_const
  · simp only [Function.update_of_ne hb]
    exact hc_vec b

/-- Exact Simplicial Stokes' Theorem on `stdSimplex (m + 1)` for any smooth ambient `m`-form `ω`
and smooth `(m + 1)`-simplex `s`. -/
theorem stokes_simplex {n m : ℕ} (ω : AmbientForm (HSpace n) m)
    (hω : ∀ r : ℕ, ContDiff ℝ r ω)
    {s : Simplex (m + 1) (HSpace n)} (hs : IsSmoothSimplex s) :
    let g := simplexExtension s
    period ω (boundary m (Finsupp.single s 1)) =
      ∫ t in S_wp_hodge_conjecture.stdSimplex (m + 1),
        extDeriv ω (g t) (fun i => fderiv ℝ g t (Pi.single i (1 : ℝ))) := by
  intro g
  have hg_eq : g = Classical.choose hs := by simp [g, simplexExtension, hs]
  have hspec := Classical.choose_spec hs
  have hg_cd : ∀ r : ℕ, ContDiff ℝ r g := by rw [hg_eq]; exact hspec.1
  let eBasis : Fin (m + 1) → Param (m + 1) := fun l => Pi.single l (1 : ℝ)
  let η : Param (m + 1) → (Param (m + 1)) [⋀^Fin m]→L[ℝ] ℂ :=
    fun t => (ω (g t)).compContinuousLinearMap (fderiv ℝ g t)
  have hreg : ∀ j : Fin (m + 1),
      Differentiable ℝ η ∧
      Differentiable ℝ (fun x => η x (j.removeNth eBasis)) ∧
      Continuous (fun t => fderiv ℝ (fun x => η x (j.removeNth eBasis)) t (eBasis j)) :=
    fun j => pullback_eval_diff_and_cont_fderiv ω hω g hg_cd (j.removeNth eBasis) (eBasis j)
  have hη_diff : Differentiable ℝ η := (hreg 0).1
  -- Step 1: Pullback commutes with extDeriv
  have hext : ∀ t : Param (m + 1),
      extDeriv ω (g t) (fun i => fderiv ℝ g t (eBasis i)) =
        ∑ j : Fin (m + 1), (-1 : ℝ) ^ j.val •
          fderiv ℝ (fun x => η x (j.removeNth eBasis)) t (eBasis j) := by
    intro t
    have hpb := extDeriv_pullback (𝕜 := ℝ) (r := (2 : ℕ))
      ((hω 1).differentiable one_ne_zero (g t))
      (hg_cd 2).contDiffAt (by norm_num)
    have hpb_val := congrArg
      (fun φ : (Param (m + 1)) [⋀^Fin (m + 1)]→L[ℝ] ℂ => φ eBasis) hpb
    change (extDeriv η t) eBasis = extDeriv ω (g t) (fun i => fderiv ℝ g t (eBasis i)) at hpb_val
    rw [← hpb_val, extDeriv_apply (hη_diff t)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [zsmul_eq_mul, Complex.real_smul]
  change period ω (boundary m (Finsupp.single s 1)) =
    ∫ t in S_wp_hodge_conjecture.stdSimplex (m + 1),
      extDeriv ω (g t) (fun i => fderiv ℝ g t (eBasis i))
  simp_rw [hext]
  -- Step 2: Pull finite sum out of the integral
  have hint_j : ∀ j : Fin (m + 1),
      IntegrableOn (fun t : Param (m + 1) =>
        (-1 : ℝ) ^ j.val • fderiv ℝ (fun x => η x (j.removeNth eBasis)) t (eBasis j))
        (S_wp_hodge_conjecture.stdSimplex (m + 1)) volume := fun j =>
    ((continuous_const (y := (-1 : ℝ) ^ j.val)).smul (hreg j).2.2).continuousOn.integrableOn_compact
      (isCompact_stdSimplex (m + 1))
  rw [integral_finsetSum Finset.univ (fun j _ => hint_j j)]
  -- Step 3: Apply Fubini + FTC + diagonal involution to each term j
  have hterm : ∀ j : Fin (m + 1),
      ∫ t in S_wp_hodge_conjecture.stdSimplex (m + 1),
        (-1 : ℝ) ^ j.val • fderiv ℝ (fun x => η x (j.removeNth eBasis)) t (eBasis j) =
      (-1 : ℝ) ^ j.val •
        ((∫ u in S_wp_hodge_conjecture.stdSimplex m,
            η (Fin.cons (1 - ∑ a, u a) u) (j.removeNth eBasis)) -
         (∫ u in S_wp_hodge_conjecture.stdSimplex m,
            η (j.insertNth 0 u) (j.removeNth eBasis))) := by
    intro j
    rw [integral_smul]
    congr 1
    rw [fubini_ftc_stdSimplex j (hreg j).2.1 (hreg j).2.2,
      simplex_diag_integral_eq j (fun x => η x (j.removeNth eBasis))]
  simp_rw [hterm, smul_sub, Finset.sum_sub_distrib]
  -- Step 4: Match the diagonal sum with simplexPeriod (simplexFace s 0) and coordinate sums with j.succ
  have hdiag :
      ∑ j : Fin (m + 1), (-1 : ℝ) ^ j.val •
        ∫ u in S_wp_hodge_conjecture.stdSimplex m,
          η (Fin.cons (1 - ∑ a, u a) u) (j.removeNth eBasis) =
      simplexPeriod ω (simplexFace s 0) := by
    have hint_d : ∀ j : Fin (m + 1),
        IntegrableOn (fun u : Param m =>
          (-1 : ℝ) ^ j.val • η (Fin.cons (1 - ∑ a, u a) u) (j.removeNth eBasis))
          (S_wp_hodge_conjecture.stdSimplex m) volume := fun j =>
      ((continuous_const (y := (-1 : ℝ) ^ j.val)).smul ((hreg j).2.1.continuous.comp
        (contDiff_faceAff m 0 1).continuous)).continuousOn.integrableOn_compact
        (isCompact_stdSimplex m)
    simp_rw [← integral_smul]
    rw [← integral_finsetSum Finset.univ (fun j _ => hint_d j),
      simplexPeriod_simplexFace_zero ω hs]
    refine setIntegral_congr_fun (measurableSet_stdSimplex m) fun u _ => ?_
    have halg := alternating_diag_face (η (faceAff m 0 u)).toAlternatingMap
    exact halg.symm
  have hcoord : ∀ j : Fin (m + 1),
      (-1 : ℝ) ^ j.val •
        ∫ u in S_wp_hodge_conjecture.stdSimplex m, η (j.insertNth 0 u) (j.removeNth eBasis) =
      ((-1 : ℚ) ^ j.val : ℂ) * simplexPeriod ω (simplexFace s j.succ) := by
    intro j
    rw [simplexPeriod_simplexFace_succ ω hs j, Complex.real_smul]
    congr 1
    · simp
  rw [hdiag]
  simp_rw [hcoord]
  -- Step 5: Expand period ω (boundary m (Finsupp.single s 1))
  have hbd : boundary m (Finsupp.single s 1) =
      ∑ i : Fin (m + 2), Finsupp.single (simplexFace s i) ((-1 : ℚ) ^ i.val) := by
    simp [boundary]
  have hper_add : ∀ c₁ c₂ : Chain m (HSpace n), period ω (c₁ + c₂) = period ω c₁ + period ω c₂ := by
    intro c₁ c₂
    unfold period
    rw [Finsupp.sum_add_index']
    · intro _; simp
    · intro _ _ _; push_cast; ring
  have hper_sum : ∀ {ι : Type} (S : Finset ι) (f : ι → Chain m (HSpace n)),
      period ω (∑ i ∈ S, f i) = ∑ i ∈ S, period ω (f i) := by
    intro ι S f
    classical
    induction S using Finset.induction_on with
    | empty => simp [period]
    | insert a S ha ih => rw [Finset.sum_insert ha, hper_add, ih, Finset.sum_insert ha]
  have hps := hper_sum Finset.univ
    (fun i : Fin (m + 2) => Finsupp.single (simplexFace s i) ((-1 : ℚ) ^ i.val))
  rw [hbd, hps, Fin.sum_univ_succ]
  have hper_single : ∀ (t : Simplex m (HSpace n)) (q : ℚ),
      period ω (Finsupp.single t q) = (q : ℂ) * simplexPeriod ω t := by
    intro t q
    unfold period
    rw [Finsupp.sum_single_index (by simp)]
  simp_rw [hper_single]
  simp only [Fin.val_zero, pow_zero, Rat.cast_one, one_mul, Fin.val_succ, pow_succ,
    Rat.cast_pow, Rat.cast_neg, mul_neg_one, neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]

/-! ## Layer 3: Tangent-Space Factorization, Homological Boundary Vanishing & Hodge Necessity -/

lemma normSum_ne_zero {n : ℕ} {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) :
    (∑ j : Fin (n + 1), z j * star (z j)) ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra! h
    exact hz (funext h)
  have hp : 0 < ∑ j : Fin (n + 1), Complex.normSq (z j) :=
    Finset.sum_pos' (fun j _ => Complex.normSq_nonneg _)
      ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩
  simpa only [Complex.star_def, Complex.mul_conj, ← Complex.ofReal_sum, ne_eq,
    Complex.ofReal_eq_zero] using hp.ne'

lemma projPt_differentiableAt_gen {n : ℕ} {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) :
    DifferentiableAt ℝ (projPt (n := n)) z := by
  apply differentiableAt_pi.mpr
  intro ⟨i, j⟩
  have hden : (∑ l : Fin (n + 1), z l * star (z l)) ≠ 0 := normSum_ne_zero hz
  have hcoord : ∀ k : Fin (n + 1), DifferentiableAt ℝ (fun w : Fin (n + 1) → ℂ => w k) z := fun k =>
    differentiableAt_pi.mp differentiableAt_id k
  have hterm : ∀ l : Fin (n + 1),
      DifferentiableAt ℝ (fun w : Fin (n + 1) → ℂ => w l * star (w l)) z := fun l =>
    (hcoord l).mul (Complex.conjCLE.differentiableAt.comp z (hcoord l))
  have hnum : DifferentiableAt ℝ (fun w : Fin (n + 1) → ℂ => w i * star (w j)) z :=
    (hcoord i).mul (Complex.conjCLE.differentiableAt.comp z (hcoord j))
  have hsum : DifferentiableAt ℝ (fun w : Fin (n + 1) → ℂ => ∑ l : Fin (n + 1), w l * star (w l)) z :=
    DifferentiableAt.fun_sum fun l _ => hterm l
  change DifferentiableAt ℝ (fun w : Fin (n + 1) → ℂ =>
    (w i * star (w j)) / ∑ l : Fin (n + 1), w l * star (w l)) z
  simp_rw [div_eq_mul_inv]
  exact hnum.mul (((differentiableAt_inv (𝕜 := ℂ) hden).restrictScalars ℝ).comp z hsum)

/-- Any smooth map landing in a smooth projective variety `X` has derivatives lying in the
tangent space of a local holomorphic chart at every interior point. -/
theorem tangent_in_chart_range {n d m : ℕ} {X : Set (HSpace n)}
    (hX : SmoothProj n d X) {g : Param m → HSpace n} (hg : Differentiable ℝ g)
    {t₀ : Param m} (ht₀ : t₀ ∈ interior (S_wp_hodge_conjecture.stdSimplex m))
    (hgX : ∀ t ∈ S_wp_hodge_conjecture.stdSimplex m, g t ∈ X) :
    ∃ (U : Set (HChartSpace d)) (chartG : HChartSpace d → (Fin (n + 1) → ℂ)) (u₀ : HChartSpace d),
      HolLiftInto X U chartG ∧ u₀ ∈ U ∧ projPt (chartG u₀) = g t₀ ∧
      ∀ v : Param m, ∃ w : HChartSpace d,
        fderiv ℝ g t₀ v = fderiv ℝ (fun t => projPt (chartG t)) u₀ w := by
  have hx₀ : g t₀ ∈ X := hgX t₀ (interior_subset ht₀)
  obtain ⟨U, V, chartG, h, hHol, hVopen, hxV, himg, hcont, hleft, hinj⟩ := hX.2.2 (g t₀) hx₀
  have hmem : g t₀ ∈ X ∩ V := ⟨hx₀, hxV⟩
  rw [← himg] at hmem
  obtain ⟨u₀, hu₀, hfu₀⟩ := hmem
  let f : HChartSpace d → HSpace n := fun u => projPt (chartG u)
  let D : HChartSpace d →L[ℝ] HSpace n := fderiv ℝ f u₀
  have hf_diff : DifferentiableAt ℝ f u₀ := by
    have hcg : DifferentiableAt ℝ chartG u₀ :=
      ((hHol.2.1 u₀ hu₀).differentiableAt (hHol.1.mem_nhds hu₀)).restrictScalars ℝ
    exact (projPt_differentiableAt_gen (hHol.2.2 u₀ hu₀).1).comp u₀ hcg
  have hf_has : HasFDerivAt f D u₀ := hf_diff.hasFDerivAt
  -- Construct continuous ℝ-linear left inverse P of D using finite dimensionality
  have hD_inj : Function.Injective D := hinj u₀ hu₀
  obtain ⟨Pₗ, hPₗ⟩ := LinearMap.exists_leftInverse_of_injective D.toLinearMap
    (LinearMap.ker_eq_bot.mpr hD_inj)
  let P : HSpace n →L[ℝ] HChartSpace d := Pₗ.toContinuousLinearMap
  have hPD : ∀ w : HChartSpace d, P (D w) = w := fun w => by
    have := LinearMap.congr_fun hPₗ w
    simpa [P] using this
  -- Define k := h ∘ g; near t₀, g maps into X ∩ V so f (k t) = g t and k is continuous at t₀
  let k : Param m → HChartSpace d := fun t => h (g t)
  have hW_mem : (interior (S_wp_hodge_conjecture.stdSimplex m) ∩ g ⁻¹' V) ∈ nhds t₀ :=
    (isOpen_interior.inter (hVopen.preimage hg.continuous)).mem_nhds ⟨ht₀, hxV⟩
  have hgk_mem : ∀ᶠ t in nhds t₀, g t ∈ X ∩ V :=
    Filter.mem_of_superset hW_mem fun t ht => ⟨hgX t (interior_subset ht.1), ht.2⟩
  have hfk : ∀ᶠ t in nhds t₀, f (k t) = g t := by
    filter_upwards [hgk_mem] with t ht
    rw [← himg] at ht
    obtain ⟨u, hu, hu_eq⟩ := ht
    simp only [k, ← hu_eq, hleft u hu, f]
  have hk_t₀ : k t₀ = u₀ := by
    simp only [k, ← hfu₀, hleft u₀ hu₀]
  have hk_cont : ContinuousAt k t₀ := by
    have h1 : ContinuousWithinAt g (interior (S_wp_hodge_conjecture.stdSimplex m) ∩ g ⁻¹' V) t₀ :=
      (hg t₀).continuousAt.continuousWithinAt
    have hmaps : MapsTo g (interior (S_wp_hodge_conjecture.stdSimplex m) ∩ g ⁻¹' V) (X ∩ V) :=
      fun t ht => ⟨hgX t (interior_subset ht.1), ht.2⟩
    have hc_within : ContinuousWithinAt k
        (interior (S_wp_hodge_conjecture.stdSimplex m) ∩ g ⁻¹' V) t₀ :=
      (hcont (g t₀) ⟨hx₀, hxV⟩).comp h1 hmaps
    exact hc_within.continuousAt hW_mem
  -- Little-o expansion of f at u₀ pulled back along k
  have hf_o : (fun u => f u - f u₀ - D (u - u₀)) =o[nhds u₀] (fun u => u - u₀) :=
    hf_has.isLittleO
  have hk_o : (fun t => f (k t) - f u₀ - D (k t - u₀)) =o[nhds t₀] (fun t => k t - u₀) := by
    have hten : Filter.Tendsto k (nhds t₀) (nhds u₀) := hk_t₀ ▸ hk_cont
    exact hf_o.comp_tendsto hten
  -- Show (k t - u₀) = O(t - t₀) via P
  have hP_err_o : (fun t => P (f (k t) - f u₀ - D (k t - u₀))) =o[nhds t₀] (fun t => k t - u₀) :=
    (P.isBigO_comp _ _).trans_isLittleO hk_o
  have hk_bound : ∀ᶠ t in nhds t₀, ‖k t - u₀‖ ≤ 2 * (‖P‖ * ‖g t - g t₀‖) := by
    have hhalf : ∀ᶠ t in nhds t₀,
        ‖P (f (k t) - f u₀ - D (k t - u₀))‖ ≤ (1 / 2 : ℝ) * ‖k t - u₀‖ :=
      hP_err_o.bound (by norm_num)
    filter_upwards [hfk, hhalf] with t hft hle
    have hid : k t - u₀ = P (g t - g t₀) - P (f (k t) - f u₀ - D (k t - u₀)) := by
      rw [← hft, ← hfu₀]
      change k t - u₀ = P (f (k t) - f u₀) - P (f (k t) - f u₀ - D (k t - u₀))
      simp only [map_sub, hPD]
      abel
    have htri : ‖k t - u₀‖ ≤ ‖P (g t - g t₀)‖ + ‖P (f (k t) - f u₀ - D (k t - u₀))‖ :=
      calc ‖k t - u₀‖ = ‖P (g t - g t₀) - P (f (k t) - f u₀ - D (k t - u₀))‖ := congrArg norm hid
        _ ≤ ‖P (g t - g t₀)‖ + ‖P (f (k t) - f u₀ - D (k t - u₀))‖ := norm_sub_le _ _
    have hPnorm : ‖P (g t - g t₀)‖ ≤ ‖P‖ * ‖g t - g t₀‖ := P.le_opNorm _
    linarith
  have hg_O : (fun t => g t - g t₀) =O[nhds t₀] (fun t => t - t₀) :=
    (hg t₀).hasFDerivAt.isBigO_sub
  have hk_O : (fun t => k t - u₀) =O[nhds t₀] (fun t => t - t₀) := by
    have h1 : (fun t => k t - u₀) =O[nhds t₀] (fun t => g t - g t₀) :=
      Asymptotics.IsBigO.of_bound (2 * ‖P‖) (by
        filter_upwards [hk_bound] with t ht
        linarith)
    exact h1.trans hg_O
  have hP_err_ot : (fun t => P (f (k t) - f u₀ - D (k t - u₀))) =o[nhds t₀] (fun t => t - t₀) :=
    hP_err_o.trans_isBigO hk_O
  -- Deduce HasFDerivAt k (P.comp (fderiv ℝ g t₀)) t₀
  have hPg_o : (fun t => P (g t - g t₀ - fderiv ℝ g t₀ (t - t₀))) =o[nhds t₀] (fun t => t - t₀) :=
    (P.isBigO_comp _ _).trans_isLittleO (hg t₀).hasFDerivAt.isLittleO
  have hk_fderiv : HasFDerivAt k (P.comp (fderiv ℝ g t₀)) t₀ := by
    rw [hasFDerivAt_iff_isLittleO]
    have hdiff_ev :
        (fun t => k t - k t₀ - (P.comp (fderiv ℝ g t₀)) (t - t₀)) =ᶠ[nhds t₀]
        (fun t => P (g t - g t₀ - fderiv ℝ g t₀ (t - t₀)) -
                  P (f (k t) - f u₀ - D (k t - u₀))) := by
      filter_upwards [hfk] with t hft
      rw [hk_t₀, ContinuousLinearMap.comp_apply, ← hft, ← hfu₀]
      change k t - u₀ - P (fderiv ℝ g t₀ (t - t₀)) =
        P (f (k t) - f u₀ - fderiv ℝ g t₀ (t - t₀)) - P (f (k t) - f u₀ - D (k t - u₀))
      simp only [map_sub, hPD]
      abel
    exact (hPg_o.sub hP_err_ot).congr' hdiff_ev.symm Filter.EventuallyEq.rfl
  -- Chain rule on f ∘ k =ᶠ g
  have hcomp_fderiv : HasFDerivAt (f ∘ k) (D.comp (P.comp (fderiv ℝ g t₀))) t₀ :=
    (hk_t₀ ▸ hf_has).comp t₀ hk_fderiv
  have hg_fderiv2 : HasFDerivAt g (D.comp (P.comp (fderiv ℝ g t₀))) t₀ :=
    hcomp_fderiv.congr_of_eventuallyEq (hfk.mono fun _ h => h.symm)
  have hfd_eq : fderiv ℝ g t₀ = D.comp (P.comp (fderiv ℝ g t₀)) := hg_fderiv2.fderiv
  refine ⟨U, chartG, u₀, hHol, hu₀, hfu₀, fun v => ⟨P (fderiv ℝ g t₀ v), ?_⟩⟩
  have := congrArg (fun F : Param m →L[ℝ] HSpace n => F v) hfd_eq
  simpa [D, f] using this

/-- Helper: `period ω` is linear in the chain `c`. -/
lemma period_add {n j : ℕ} (ω : AmbientForm (HSpace n) j) (c₁ c₂ : Chain j (HSpace n)) :
    period ω (c₁ + c₂) = period ω c₁ + period ω c₂ := by
  unfold period
  rw [Finsupp.sum_add_index']
  · intro _; simp
  · intro _ _ _; push_cast; ring

lemma period_smul {n j : ℕ} (ω : AmbientForm (HSpace n) j) (q : ℚ) (c : Chain j (HSpace n)) :
    period ω (q • c) = (q : ℂ) * period ω c := by
  induction c using Finsupp.induction_linear with
  | zero => simp [period]
  | add f g hf hg => rw [smul_add, period_add, hf, hg, period_add]; ring
  | single s r =>
    unfold period
    rw [Finsupp.smul_single, Finsupp.sum_single_index (by simp),
      Finsupp.sum_single_index (by simp)]
    simp only [smul_eq_mul, Rat.cast_mul]
    ring

lemma period_sub {n j : ℕ} (ω : AmbientForm (HSpace n) j) (c₁ c₂ : Chain j (HSpace n)) :
    period ω (c₁ - c₂) = period ω c₁ - period ω c₂ := by
  have h1 : c₁ - c₂ = c₁ + (-1 : ℚ) • c₂ := by ext s; simp [sub_eq_add_neg]
  rw [h1, period_add, period_smul]
  simp [sub_eq_add_neg]

/-- **Homological Period Invariance (via Simplicial Stokes):**
For any smooth projective variety `X`, every `OffDiagonalTest X d k ω` has vanishing period on
the boundary of every smooth `(2*k+1)`-chain in `X`. -/
theorem period_boundary_eq_zero {n d k : ℕ} {X : Set (HSpace n)}
    (hX : SmoothProj n d X)
    {ω : AmbientForm (HSpace n) (2 * k)} (hω : OffDiagonalTest X d k ω)
    {b : Chain (2 * k + 1) (HSpace n)} (hbX : ChainIn X b) (hbS : IsSmoothChain b) :
    period ω (boundary (2 * k) b) = 0 := by
  have hsingle : ∀ s : Simplex (2 * k + 1) (HSpace n),
      (∀ t, s t ∈ X) → IsSmoothSimplex s →
      period ω (boundary (2 * k) (Finsupp.single s 1)) = 0 := by
    intro s hsX hsS
    rw [stokes_simplex ω hω.1 hsS]
    let g := simplexExtension s
    have hg_eq : g = Classical.choose hsS := by simp [g, simplexExtension, hsS]
    have hspec := Classical.choose_spec hsS
    have hg_diff : Differentiable ℝ g := by
      rw [hg_eq]; exact (hspec.1 1).differentiable one_ne_zero
    have hgX : ∀ t ∈ S_wp_hodge_conjecture.stdSimplex (2 * k + 1), g t ∈ X := by
      intro t ht
      have h1 : g t = s (toBary t ht) := by
        rw [hg_eq]; simpa [toBary_succ] using hspec.2 (toBary t ht)
      rw [h1]
      exact hsX _
    -- Frontier of convex stdSimplex has measure zero, so restrict integral to interior
    have hfront : volume (S_wp_hodge_conjecture.stdSimplex (2 * k + 1) \
        interior (S_wp_hodge_conjecture.stdSimplex (2 * k + 1))) = 0 := by
      refine measure_mono_null ?_ ((convex_stdSimplex (2 * k + 1)).addHaar_frontier volume)
      intro t ht
      exact ⟨subset_closure ht.1, ht.2⟩
    have hae : S_wp_hodge_conjecture.stdSimplex (2 * k + 1) =ᵐ[volume]
        interior (S_wp_hodge_conjecture.stdSimplex (2 * k + 1)) := by
      rw [MeasureTheory.ae_eq_set]
      refine ⟨hfront, ?_⟩
      rw [Set.sdiff_eq_empty.mpr interior_subset, measure_empty]
    rw [setIntegral_congr_set hae]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
    obtain ⟨U, chartG, u₀, hHol, hu₀, hfu₀, htan⟩ := tangent_in_chart_range hX hg_diff ht hgX
    choose w hw using fun i : Fin (2 * k + 1) => htan (Pi.single i (1 : ℝ))
    rcases hω with ⟨_, a, b', _, _, htest⟩
    have hclosed := (htest U chartG hHol u₀ hu₀).1 w
    have hfun : (fun i : Fin (2 * k + 1) => fderiv ℝ g t (Pi.single i (1 : ℝ))) =
        (fun i => fderiv ℝ (fun r => projPt (chartG r)) u₀ (w i)) := funext hw
    change extDeriv ω (g t) (fun i => fderiv ℝ g t (Pi.single i (1 : ℝ))) = 0
    rw [← hfu₀, hfun]
    exact hclosed
  -- Expand b as a finite sum over its support
  have hsum_b : b = ∑ s ∈ b.support, (b s) • Finsupp.single s (1 : ℚ) := by
    conv_lhs => rw [← Finsupp.sum_single b]
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp [Finsupp.smul_single]
  rw [hsum_b, map_sum]
  have hper_sum : ∀ (S : Finset (Simplex (2 * k + 1) (HSpace n)))
      (f : Simplex (2 * k + 1) (HSpace n) → Chain (2 * k) (HSpace n)),
      period ω (∑ s ∈ S, f s) = ∑ s ∈ S, period ω (f s) := by
    intro S f
    classical
    induction S using Finset.induction_on with
    | empty => simp [period]
    | insert a S ha ih => rw [Finset.sum_insert ha, period_add, ih, Finset.sum_insert ha]
  rw [hper_sum]
  refine Finset.sum_eq_zero fun s hs => ?_
  have hne : b s ≠ 0 := Finsupp.mem_support_iff.mp hs
  rw [map_smul, period_smul, hsingle s (hbX s hne) (hbS s hne), mul_zero]

/-- Smoothly homologous `2k`-chains in a smooth projective variety `X` have identical periods
against every `OffDiagonalTest X d k ω`. -/
theorem period_eq_of_smooth_homologous {n d k : ℕ} {X : Set (HSpace n)}
    (hX : SmoothProj n d X)
    {ω : AmbientForm (HSpace n) (2 * k)} (hω : OffDiagonalTest X d k ω)
    {c₁ c₂ : Chain (2 * k) (HSpace n)} {b : Chain (2 * k + 1) (HSpace n)}
    (hbX : ChainIn X b) (hbS : IsSmoothChain b) (hdiff : boundary (2 * k) b = c₁ - c₂) :
    period ω c₁ = period ω c₂ := by
  have h0 : period ω (c₁ - c₂) = 0 := by
    rw [← hdiff]
    exact period_boundary_eq_zero hX hω hbX hbS
  rw [period_sub] at h0
  exact sub_eq_zero.mp h0

/-! ### Hodge Necessity on Smooth `k`-Dimensional Projective Subvarieties -/

/-- Explicit ℝ-linear equivalence between `HChartSpace d` and `(Fin 2 × Fin d → ℝ)`. -/
def chartRealEquiv (d : ℕ) : HChartSpace d ≃ₗ[ℝ] (Fin 2 × Fin d → ℝ) where
  toFun w p := if p.1 = 0 then (w p.2).re else (w p.2).im
  invFun f i := ⟨f (0, i), f (1, i)⟩
  left_inv w := by funext i; exact Complex.eta (w i)
  right_inv f := by funext ⟨a, i⟩; fin_cases a <;> rfl
  map_add' w₁ w₂ := by funext ⟨a, i⟩; fin_cases a <;> simp
  map_smul' r w := by funext ⟨a, i⟩; fin_cases a <;> simp

lemma alternating_top_circle_inv {d : ℕ}
    (α : AlternatingMap ℝ (HChartSpace d) ℂ (Fin (2 * d)))
    (z : ℂ) (hz : ‖z‖ = 1) (v : Fin (2 * d) → HChartSpace d) :
    α (fun j => z • v j) = α v := by
  let rot : HChartSpace d →ₗ[ℝ] HChartSpace d :=
    { toFun := fun w => z • w
      map_add' := fun w₁ w₂ => smul_add z w₁ w₂
      map_smul' := fun r w => by
        change z • (r • w) = r • (z • w)
        funext i
        simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul]
        ring }
  let b0 : Module.Basis (Fin 2 × Fin d) ℝ (HChartSpace d) :=
    Module.Basis.ofEquivFun (chartRealEquiv d)
  have hdet_eq : LinearMap.det rot = 1 := by
    rw [← LinearMap.det_toMatrix b0]
    let B : Matrix (Fin 2) (Fin 2) ℝ :=
      fun a c => if a = 0 then (if c = 0 then z.re else -z.im)
                 else (if c = 0 then z.im else z.re)
    have hbd : LinearMap.toMatrix b0 b0 rot = Matrix.blockDiagonal (fun _ : Fin d => B) := by
      ext ⟨a, i⟩ ⟨c, j⟩
      rw [LinearMap.toMatrix_apply, Matrix.blockDiagonal_apply]
      simp only [b0, Module.Basis.ofEquivFun_repr_apply, Module.Basis.coe_ofEquivFun]
      by_cases hij : i = j
      · subst hij
        fin_cases a <;> fin_cases c <;>
          simp [chartRealEquiv, rot, B, Pi.single_apply]
      · fin_cases a <;> fin_cases c <;>
          simp [chartRealEquiv, rot, B, hij, Pi.single_apply]
    rw [hbd, Matrix.det_blockDiagonal]
    have hdetB : B.det = 1 := by
      rw [Matrix.det_fin_two]
      simp only [B, ↓reduceIte, Fin.isValue, one_ne_zero]
      have hnsq : Complex.normSq z = 1 := by
        rw [Complex.normSq_eq_norm_sq, hz, one_pow]
      rw [Complex.normSq_apply] at hnsq
      linarith
    simp [hdetB]
  let e : (Fin 2 × Fin d) ≃ Fin (2 * d) := finProdFinEquiv
  let b : Module.Basis (Fin (2 * d)) ℝ (HChartSpace d) := b0.reindex e
  have hre : (α (fun j => rot (v j))).re = (α v).re := by
    let αre : AlternatingMap ℝ (HChartSpace d) ℝ (Fin (2 * d)) :=
      Complex.reCLM.toLinearMap.compAlternatingMap α
    have h1 : αre = αre b • b.det := αre.eq_smul_basis_det b
    change αre (rot ∘ v) = αre v
    rw [h1]
    simp [Module.Basis.det_comp, hdet_eq]
  have him : (α (fun j => rot (v j))).im = (α v).im := by
    let αim : AlternatingMap ℝ (HChartSpace d) ℝ (Fin (2 * d)) :=
      Complex.imCLM.toLinearMap.compAlternatingMap α
    have h1 : αim = αim b • b.det := αim.eq_smul_basis_det b
    change αim (rot ∘ v) = αim v
    rw [h1]
    simp [Module.Basis.det_comp, hdet_eq]
  exact Complex.ext hre him

theorem offDiagonalTest_top_vanishes {n d : ℕ} {X : Set (HSpace n)}
    {ω : AmbientForm (HSpace n) (2 * d)} (hω : OffDiagonalTest X d d ω)
    {U : Set (HChartSpace d)} {g : HChartSpace d → (Fin (n + 1) → ℂ)}
    (hU : HolLiftInto X U g) {u : HChartSpace d} (hu : u ∈ U)
    (v : Fin (2 * d) → HChartSpace d) :
    ω (projPt (g u)) (fun j => fderiv ℝ (fun t => projPt (g t)) u (v j)) = 0 := by
  rcases hω with ⟨_, a, b, hab, hne, htest⟩
  have hrot := (htest U g hU u hu).2
  let D := fderiv ℝ (fun t => projPt (g t)) u
  let α : AlternatingMap ℝ (HChartSpace d) ℂ (Fin (2 * d)) :=
    (ω (projPt (g u))).toAlternatingMap.compLinearMap D.toLinearMap
  have hinv : ∀ z : ℂ, ‖z‖ = 1 → (z ^ a * (star z) ^ b) * α v = α v := by
    intro z hz
    exact (hrot z hz v).symm.trans (alternating_top_circle_inv α z hz v)
  let diff : ℝ := (a : ℝ) - (b : ℝ)
  have hdiff_ne : diff ≠ 0 := by
    intro h0; apply hne
    exact Nat.cast_injective (sub_eq_zero.mp h0)
  let θ : ℝ := Real.pi / diff
  let z : ℂ := Complex.exp (θ * Complex.I)
  have hz : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hstar : star z = Complex.exp (-(θ * Complex.I)) := by
    simp [z, ← Complex.exp_conj]
  have hpow : z ^ a * (star z) ^ b = -1 := by
    rw [hstar, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    have hexp : (a : ℂ) * (↑θ * Complex.I) + (b : ℂ) * -(↑θ * Complex.I) = Real.pi * Complex.I := by
      have hsub : ((a : ℂ) - (b : ℂ)) = (diff : ℂ) := by simp [diff]
      have hdiffC : (diff : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdiff_ne
      calc
        (a : ℂ) * (↑θ * Complex.I) + (b : ℂ) * -(↑θ * Complex.I)
            = ((a : ℂ) - (b : ℂ)) * (↑θ * Complex.I) := by ring
        _ = (diff : ℂ) * (((Real.pi : ℂ) / (diff : ℂ)) * Complex.I) := by
            rw [hsub]; simp [θ]
        _ = Real.pi * Complex.I := by field_simp [hdiffC]
    rw [hexp, Complex.exp_pi_mul_I]
  have hneg := hinv z hz
  rw [hpow] at hneg
  change α v = 0
  have : (2 : ℂ) * α v = 0 := by linear_combination -hneg
  exact (mul_eq_zero.mp this).resolve_left two_ne_zero

/-- An `OffDiagonalTest X d k ω` restricts to an `OffDiagonalTest Y k k ω` on any subset `Y ⊆ X`
when `k ≤ d` (by adding `d - k` dummy chart coordinates). -/
theorem offDiagonalTest_restrict_subvariety {n d k : ℕ} {X Y : Set (HSpace n)}
    (hYX : Y ⊆ X) (hkd : k ≤ d)
    {ω : AmbientForm (HSpace n) (2 * k)} (hω : OffDiagonalTest X d k ω) :
    OffDiagonalTest Y k k ω := by
  rcases hω with ⟨hcd, a, b, hab, hne, htest⟩
  refine ⟨hcd, a, b, hab, hne, ?_⟩
  intro U g hHol u hu
  -- Define ℂ-linear projection π : HChartSpace d →L[ℂ] HChartSpace k and right inverse ι
  let πC : HChartSpace d →L[ℂ] HChartSpace k :=
    ContinuousLinearMap.pi fun i : Fin k => ContinuousLinearMap.proj (R := ℂ) (Fin.castLE hkd i)
  let ιC : HChartSpace k →L[ℂ] HChartSpace d :=
    ContinuousLinearMap.pi fun j : Fin d =>
      if h : j.val < k then ContinuousLinearMap.proj (R := ℂ) ⟨j.val, h⟩ else 0
  have hπι : ∀ w : HChartSpace k, πC (ιC w) = w := fun w => by
    funext i
    simp only [πC, ιC, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply,
      Fin.val_castLE, i.isLt, ↓reduceDIte]
  let U' : Set (HChartSpace d) := πC ⁻¹' U
  let g' : HChartSpace d → (Fin (n + 1) → ℂ) := g ∘ πC
  have hHol' : HolLiftInto X U' g' := by
    refine ⟨hHol.1.preimage πC.continuous, ?_, ?_⟩
    · exact hHol.2.1.comp πC.differentiable.differentiableOn (Set.mapsTo_preimage πC U)
    · intro u' hu'
      exact ⟨(hHol.2.2 (πC u') hu').1, hYX (hHol.2.2 (πC u') hu').2⟩
  have hu' : ιC u ∈ U' := by change πC (ιC u) ∈ U; rw [hπι]; exact hu
  have hspec := htest U' g' hHol' (ιC u) hu'
  have hfg_diff : DifferentiableAt ℝ (fun t => projPt (g t)) u :=
    (projPt_differentiableAt_gen (hHol.2.2 u hu).1).comp u
      (((hHol.2.1 u hu).differentiableAt (hHol.1.mem_nhds hu)).restrictScalars ℝ)
  have hchain : ∀ w : HChartSpace k,
      fderiv ℝ (fun t => projPt (g' t)) (ιC u) (ιC w) =
        fderiv ℝ (fun t => projPt (g t)) u w := by
    intro w
    have hcomp : (fun t => projPt (g' t)) = (fun t => projPt (g t)) ∘ (πC : HChartSpace d → HChartSpace k) := rfl
    rw [hcomp, fderiv_comp (ιC u) (by rw [hπι]; exact hfg_diff) (πC.differentiableAt.restrictScalars ℝ)]
    simp only [ContinuousLinearMap.comp_apply, hπι]
    have hder : fderiv ℝ (fun t : HChartSpace d => πC t) (ιC u) (ιC w) = w := by
      have h1 := (πC.restrictScalars ℝ).hasFDerivAt (x := ιC u)
      change fderiv ℝ (πC.restrictScalars ℝ) (ιC u) (ιC w) = w
      rw [h1.fderiv]
      exact hπι w
    rw [hder]
  have hpt : projPt (g' (ιC u)) = projPt (g u) := by
    change projPt (g (πC (ιC u))) = projPt (g u); rw [hπι]
  constructor
  · intro v
    have h1 := hspec.1 (fun j => ιC (v j))
    simpa only [hpt, hchain] using h1
  · intro z hz v
    have h1 := hspec.2 z hz (fun j => ιC (v j))
    have hsmul : ∀ j, z • ιC (v j) = ιC (z • v j) := fun j => (ιC.map_smul z (v j)).symm
    simpa only [hpt, hsmul, hchain] using h1

/-- Every smooth `2k`-chain supported on a smooth `k`-dimensional projective subvariety `Y ⊆ X`
has vanishing period against every `OffDiagonalTest X d k ω`. -/
theorem period_vanishes_on_smooth_subvariety {n d k : ℕ} {X Y : Set (HSpace n)}
    (hY : SmoothProj n k Y) (hYX : Y ⊆ X) (hkd : k ≤ d)
    {ω : AmbientForm (HSpace n) (2 * k)} (hω : OffDiagonalTest X d k ω)
    {a : Chain (2 * k) (HSpace n)} (haY : ChainIn Y a) (haS : IsSmoothChain a) :
    period ω a = 0 := by
  have hωY : OffDiagonalTest Y k k ω := offDiagonalTest_restrict_subvariety hYX hkd hω
  have hsingle : ∀ s : Simplex (2 * k) (HSpace n),
      (∀ t, s t ∈ Y) → IsSmoothSimplex s → simplexPeriod ω s = 0 := by
    intro s hsY hsS
    let g := simplexExtension s
    have hg_eq : g = Classical.choose hsS := by simp [g, simplexExtension, hsS]
    have hspec := Classical.choose_spec hsS
    have hg_diff : Differentiable ℝ g := by
      rw [hg_eq]; exact (hspec.1 1).differentiable one_ne_zero
    have hgY : ∀ t ∈ S_wp_hodge_conjecture.stdSimplex (2 * k), g t ∈ Y := by
      intro t ht
      have h1 : g t = s (toBary t ht) := by
        rw [hg_eq]; simpa [toBary_succ] using hspec.2 (toBary t ht)
      rw [h1]; exact hsY _
    have hfront : volume (S_wp_hodge_conjecture.stdSimplex (2 * k) \
        interior (S_wp_hodge_conjecture.stdSimplex (2 * k))) = 0 := by
      refine measure_mono_null ?_ ((convex_stdSimplex (2 * k)).addHaar_frontier volume)
      intro t ht; exact ⟨subset_closure ht.1, ht.2⟩
    have hae : S_wp_hodge_conjecture.stdSimplex (2 * k) =ᵐ[volume]
        interior (S_wp_hodge_conjecture.stdSimplex (2 * k)) := by
      rw [MeasureTheory.ae_eq_set]
      refine ⟨hfront, ?_⟩
      rw [Set.sdiff_eq_empty.mpr interior_subset, measure_empty]
    unfold simplexPeriod
    rw [setIntegral_congr_set hae]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
    obtain ⟨U, chartG, u₀, hHol, hu₀, hfu₀, htan⟩ := tangent_in_chart_range hY hg_diff ht hgY
    choose w hw using fun i : Fin (2 * k) => htan (Pi.single i (1 : ℝ))
    have hfun : (fun i : Fin (2 * k) => fderiv ℝ g t (Pi.single i (1 : ℝ))) =
        (fun i => fderiv ℝ (fun r => projPt (chartG r)) u₀ (w i)) := funext hw
    change ω (g t) (fun i => fderiv ℝ g t (Pi.single i (1 : ℝ))) = 0
    rw [← hfu₀, hfun]
    exact offDiagonalTest_top_vanishes hωY hHol hu₀ w
  unfold period
  rw [Finsupp.sum]
  refine Finset.sum_eq_zero fun s hs => ?_
  have hne : a s ≠ 0 := Finsupp.mem_support_iff.mp hs
  rw [hsingle s (haY s hne) (haS s hne), mul_zero]

/-- **Necessity Direction of the Hodge Conjecture (for Smooth Projective Subvarieties):**
If a `2k`-chain `c` in a smooth projective variety `X` is smoothly homologous in `X` to a smooth
`2k`-chain `a` supported on a smooth `k`-dimensional projective subvariety `Y ⊆ X` (`k ≤ d`),
then every off-diagonal test period of `c` vanishes. -/
theorem hodge_necessity_smooth {n d k : ℕ} {X Y : Set (HSpace n)}
    (hX : SmoothProj n d X) (hY : SmoothProj n k Y) (hYX : Y ⊆ X) (hkd : k ≤ d)
    {c a : Chain (2 * k) (HSpace n)} {b : Chain (2 * k + 1) (HSpace n)}
    (haY : ChainIn Y a) (haS : IsSmoothChain a)
    (hbX : ChainIn X b) (hbS : IsSmoothChain b)
    (hdiff : boundary (2 * k) b = c - a) :
    ∀ ω : AmbientForm (HSpace n) (2 * k), OffDiagonalTest X d k ω → period ω c = 0 := by
  intro ω hω
  rw [period_eq_of_smooth_homologous hX hω hbX hbS hdiff]
  exact period_vanishes_on_smooth_subvariety hY hYX hkd hω haY haS




/-! ## Smooth chains form a subcomplex -/

section SmoothSubcomplex

theorem isSmoothSimplex_face {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Simplex (m + 1) E} (hs : IsSmoothSimplex s) (i : Fin (m + 2)) :
    IsSmoothSimplex (simplexFace s i) := by
  obtain ⟨g, hg, hgs⟩ := hs
  refine ⟨fun u => g (faceAff m i u), fun r => (hg r).comp (contDiff_faceAff m i r), fun t => ?_⟩
  show g (faceAff m i (fun a => t.val a.succ)) = s (_root_.stdSimplex.map i.succAbove t)
  rw [faceAff_bary]
  exact hgs _

/-- The smooth chains, as a submodule of all chains. -/
def smoothChains (k : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Submodule ℚ (Chain k E) :=
  Finsupp.supported ℚ ℚ {s : Simplex k E | IsSmoothSimplex s}

theorem mem_smoothChains_iff {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : Chain k E) : c ∈ smoothChains k E ↔ IsSmoothChain c := by
  simp only [smoothChains, Finsupp.mem_supported, IsSmoothChain]
  constructor
  · intro h s hs
    exact h (Finsupp.mem_support_iff.2 hs)
  · intro h s hs
    exact h s (Finsupp.mem_support_iff.1 hs)

theorem isSmoothChain_zero {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsSmoothChain (0 : Chain k E) := by
  rw [← mem_smoothChains_iff]; exact Submodule.zero_mem _

theorem isSmoothChain_add {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : Chain k E} (ha : IsSmoothChain a) (hb : IsSmoothChain b) : IsSmoothChain (a + b) := by
  rw [← mem_smoothChains_iff] at *; exact Submodule.add_mem _ ha hb

theorem isSmoothChain_smul {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : ℚ) {a : Chain k E} (ha : IsSmoothChain a) : IsSmoothChain (q • a) := by
  rw [← mem_smoothChains_iff] at *; exact Submodule.smul_mem _ q ha

theorem isSmoothChain_neg {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : Chain k E} (ha : IsSmoothChain a) : IsSmoothChain (-a) := by
  rw [← mem_smoothChains_iff] at *; exact Submodule.neg_mem _ ha

theorem isSmoothChain_sub {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : Chain k E} (ha : IsSmoothChain a) (hb : IsSmoothChain b) : IsSmoothChain (a - b) := by
  rw [← mem_smoothChains_iff] at *; exact Submodule.sub_mem _ ha hb

theorem isSmoothChain_single {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Simplex k E} (hs : IsSmoothSimplex s) (q : ℚ) : IsSmoothChain (Finsupp.single s q) := by
  rw [← mem_smoothChains_iff]
  exact Finsupp.single_mem_supported ℚ q hs

/-- The boundary of a smooth chain is smooth: smooth chains form a subcomplex. -/
theorem isSmoothChain_boundary {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : Chain (m + 1) E} (hb : IsSmoothChain b) : IsSmoothChain (boundary m b) := by
  rw [← mem_smoothChains_iff]
  unfold boundary
  rw [Finsupp.linearCombination_apply]
  refine Submodule.finsuppSum_mem _ _ _ _ fun s hs => ?_
  refine Submodule.smul_mem _ _ ?_
  refine Submodule.sum_mem _ fun i _ => ?_
  exact Finsupp.single_mem_supported ℚ _ (isSmoothSimplex_face (hb s hs) i)

end SmoothSubcomplex


/-! ## Smooth Prism Homotopy Operator and Smooth Homotopy Invariance of Periods -/

section SmoothPrism

/-- Pushforward of a `k`-simplex along a continuous map `f : C(E, F)`. -/
def pushSimplex {k : ℕ} {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (f : C(E, F)) (s : Simplex k E) : Simplex k F :=
  f.comp s

/-- Pushforward of a `k`-chain along a continuous map `f : C(E, F)`. -/
noncomputable def pushChain {k : ℕ} {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (f : C(E, F)) : Chain k E →ₗ[ℚ] Chain k F :=
  Finsupp.linearCombination ℚ (fun s => Finsupp.single (pushSimplex f s) (1 : ℚ))

lemma pushChain_single {k : ℕ} {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (f : C(E, F)) (s : Simplex k E) (q : ℚ) :
    pushChain f (Finsupp.single s q) = Finsupp.single (pushSimplex f s) q := by
  simp [pushChain, Finsupp.smul_single]

lemma pushSimplex_id {k : ℕ} {E : Type*} [TopologicalSpace E] (s : Simplex k E) :
    pushSimplex (ContinuousMap.id E) s = s := rfl

theorem pushChain_id {k : ℕ} {E : Type*} [TopologicalSpace E] (c : Chain k E) :
    pushChain (ContinuousMap.id E) c = c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single s q => simp [pushChain_single, pushSimplex_id]

theorem pushChain_comp {k : ℕ} {E F G : Type*}
    [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace G]
    (g : C(F, G)) (f : C(E, F)) (c : Chain k E) :
    pushChain (g.comp f) c = pushChain g (pushChain f c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single s q => simp [pushChain_single, pushSimplex, ContinuousMap.comp_assoc]

lemma simplexFace_pushSimplex {k : ℕ} {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (f : C(E, F)) (s : Simplex (k + 1) E) (i : Fin (k + 2)) :
    simplexFace (pushSimplex f s) i = pushSimplex f (simplexFace s i) := rfl

theorem boundary_pushChain {k : ℕ} {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (f : C(E, F)) (c : Chain (k + 1) E) :
    boundary k (pushChain f c) = pushChain f (boundary k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single s q =>
    rw [pushChain_single]
    have hs : Finsupp.single s q = q • Finsupp.single s (1 : ℚ) := by simp [Finsupp.smul_single]
    have hps : Finsupp.single (pushSimplex f s) q = q • Finsupp.single (pushSimplex f s) (1 : ℚ) := by
      simp [Finsupp.smul_single]
    rw [hs, hps, map_smul, map_smul, map_smul]
    congr 1
    simp only [boundary, Finsupp.linearCombination_single, one_smul, map_sum, pushChain_single,
      simplexFace_pushSimplex]

theorem chainIn_pushChain {k : ℕ} {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {X : Set E} {Y : Set F} (f : C(E, F)) (hf : MapsTo f X Y)
    {c : Chain k E} (hc : ChainIn X c) : ChainIn Y (pushChain f c) := by
  intro s hs t
  have hmem : pushChain f c ∈ Finsupp.supported ℚ ℚ {u : Simplex k F | ∀ x, u x ∈ Y} := by
    unfold pushChain
    rw [Finsupp.linearCombination_apply]
    refine Submodule.finsuppSum_mem _ _ _ _ fun u hu => ?_
    refine Submodule.smul_mem _ _ ?_
    refine Finsupp.single_mem_supported ℚ (1 : ℚ) ?_
    intro x
    exact hf (hc u hu x)
  rw [Finsupp.mem_supported] at hmem
  exact hmem (Finsupp.mem_support_iff.mpr hs) t

theorem isSmoothSimplex_pushSimplex {k : ℕ} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : C(E, F)} (hf : ∀ r : ℕ, ContDiff ℝ r f)
    {s : Simplex k E} (hs : IsSmoothSimplex s) : IsSmoothSimplex (pushSimplex f s) := by
  obtain ⟨g, hg, hgs⟩ := hs
  refine ⟨fun u => f (g u), fun r => (hf r).comp (hg r), fun t => ?_⟩
  change f (g (fun i => t.val i.succ)) = f (s t)
  rw [hgs]

theorem isSmoothChain_pushChain {k : ℕ} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : C(E, F)} (hf : ∀ r : ℕ, ContDiff ℝ r f)
    {c : Chain k E} (hc : IsSmoothChain c) : IsSmoothChain (pushChain f c) := by
  rw [← mem_smoothChains_iff]
  unfold pushChain
  rw [Finsupp.linearCombination_apply]
  refine Submodule.finsuppSum_mem _ _ _ _ fun s hs => ?_
  refine Submodule.smul_mem _ _ ?_
  exact Finsupp.single_mem_supported ℚ _ (isSmoothSimplex_pushSimplex hf (hc s hs))

/-- Time-slice of a homotopy `H : C(ℝ × E, F)` at `τ : ℝ`. -/
def homotopyAt {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (H : C(ℝ × E, F)) (τ : ℝ) : C(E, F) :=
  ⟨fun x => H (τ, x), H.continuous.comp (continuous_const.prodMk continuous_id)⟩

/-- Time coordinate `τ_p(t) = ∑_{j > p} t_j` for the `p`-th prism simplex of `Δ^m × [0, 1]`. -/
def prismTime (m : ℕ) (p : Fin (m + 1)) : C(BarySimplex (m + 1), ℝ) :=
  ⟨fun t => ∑ j : Fin (m + 2) with p.val < j.val, t.val j,
    continuous_finsetSum _ fun j _ => (continuous_apply j).comp continuous_subtype_val⟩

lemma prismTime_mem_Icc {m : ℕ} (p : Fin (m + 1)) (t : BarySimplex (m + 1)) :
    prismTime m p t ∈ Set.Icc (0 : ℝ) 1 := by
  simp only [Set.mem_Icc, prismTime, ContinuousMap.coe_mk]
  refine ⟨Finset.sum_nonneg fun j _ => t.property.1 j, ?_⟩
  calc
    ∑ j : Fin (m + 2) with p.val < j.val, t.val j
        ≤ ∑ j : Fin (m + 2), t.val j :=
          Finset.sum_le_univ_sum_of_nonneg fun j => t.property.1 j
    _ = 1 := t.property.2

/-- Vertex collapse map `Fin (m + 2) → Fin (m + 1)` merging `p.castSucc` and `p.succ` onto `p`. -/
def prismCollapse {m : ℕ} (p : Fin (m + 1)) (j : Fin (m + 2)) : Fin (m + 1) :=
  if h : j.val ≤ p.val then ⟨j.val, by omega⟩ else ⟨j.val - 1, by omega⟩

lemma prismCollapse_val {m : ℕ} (p : Fin (m + 1)) (j : Fin (m + 2)) :
    (prismCollapse p j).val = if j.val ≤ p.val then j.val else j.val - 1 := by
  unfold prismCollapse; split_ifs <;> rfl

lemma succAbove_val {n : ℕ} (i : Fin (n + 1)) (k : Fin n) :
    (i.succAbove k).val = if k.val < i.val then k.val else k.val + 1 := by
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
  split_ifs <;> rfl

/-- Spatial projection `π_p : BarySimplex (m + 1) → BarySimplex m` for the `p`-th prism simplex. -/
noncomputable def prismSpace (m : ℕ) (p : Fin (m + 1)) :
    C(BarySimplex (m + 1), BarySimplex m) :=
  ⟨_root_.stdSimplex.map (prismCollapse p), _root_.stdSimplex.continuous_map (prismCollapse p)⟩

/-- The `p`-th `(m + 1)`-simplex of the prism triangulation of `H` applied to `s`. -/
noncomputable def prismSimplex {m : ℕ} {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (H : C(ℝ × E, F)) (s : Simplex m E) (p : Fin (m + 1)) : Simplex (m + 1) F :=
  H.comp ((prismTime m p).prodMk (s.comp (prismSpace m p)))

/-- The simplicial prism operator `P : Chain m E →ₗ[ℚ] Chain (m + 1) F` for a homotopy `H`. -/
noncomputable def prism {m : ℕ} {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (H : C(ℝ × E, F)) : Chain m E →ₗ[ℚ] Chain (m + 1) F :=
  Finsupp.linearCombination ℚ (fun s =>
    ∑ p : Fin (m + 1), Finsupp.single (prismSimplex H s p) ((-1 : ℚ) ^ p.val))

lemma prism_single {m : ℕ} {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (H : C(ℝ × E, F)) (s : Simplex m E) :
    prism H (Finsupp.single s (1 : ℚ)) =
      ∑ p : Fin (m + 1), Finsupp.single (prismSimplex H s p) ((-1 : ℚ) ^ p.val) := by
  simp [prism]

/-! ### Face identities of `prismSimplex` -/

lemma prismTime_comp_face {m : ℕ} (p : Fin (m + 1)) (i : Fin (m + 2)) (t : BarySimplex m) :
    prismTime m p (_root_.stdSimplex.map i.succAbove t) =
      ∑ k : Fin (m + 1) with p.val < (i.succAbove k).val, t.val k := by
  simp only [prismTime, ContinuousMap.coe_mk]
  have hmap : ∀ j : Fin (m + 2),
      (_root_.stdSimplex.map i.succAbove t).val j =
        ∑ k : Fin (m + 1) with i.succAbove k = j, t.val k := fun j => by
    change (FunOnFinite.linearMap ℝ ℝ i.succAbove t.val) j = _
    rw [FunOnFinite.linearMap_apply_apply]
  simp_rw [hmap]
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ => x.2) ?hi ?hinj ?hsurj ?hval
  · intro ⟨j, k⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [hx.2]; exact hx.1
  · intro ⟨j₁, k₁⟩ hx₁ ⟨j₂, k₂⟩ hx₂ hk
    simp only at hk; subst hk
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
    have hj : j₁ = j₂ := hx₁.2.symm.trans hx₂.2
    subst hj; rfl
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact ⟨⟨i.succAbove k, k⟩, by simp [hk], rfl⟩
  · intro _ _; rfl

/-- Face `i = 0` of `prismSimplex H s 0` is `pushSimplex (homotopyAt H 1) s`. -/
lemma simplexFace_prismSimplex_zero_zero {m : ℕ} {E F : Type*}
    [TopologicalSpace E] [TopologicalSpace F] (H : C(ℝ × E, F)) (s : Simplex m E) :
    simplexFace (prismSimplex H s 0) 0 = pushSimplex (homotopyAt H 1) s := by
  ext t
  change H (prismTime m 0 (_root_.stdSimplex.map (0 : Fin (m + 2)).succAbove t),
      s (_root_.stdSimplex.map (prismCollapse 0) (_root_.stdSimplex.map (0 : Fin (m + 2)).succAbove t))) =
    H (1, s t)
  apply congrArg H
  apply congrArg₂ Prod.mk
  · rw [prismTime_comp_face]
    have hfilt : (Finset.univ.filter fun k : Fin (m + 1) =>
        (0 : Fin (m + 1)).val < ((0 : Fin (m + 2)).succAbove k).val) = Finset.univ := by
      ext k; simp
    rw [hfilt, t.property.2]
  · apply congrArg s
    rw [_root_.stdSimplex.map_comp_apply]
    have hcomp : prismCollapse (0 : Fin (m + 1)) ∘ (0 : Fin (m + 2)).succAbove = id := by
      funext k; apply Fin.ext
      simp [prismCollapse]
    rw [hcomp, _root_.stdSimplex.map_id_apply]

/-- Face `i = Fin.last (m + 1)` of `prismSimplex H s (Fin.last m)` is `pushSimplex (homotopyAt H 0) s`. -/
lemma simplexFace_prismSimplex_last_last {m : ℕ} {E F : Type*}
    [TopologicalSpace E] [TopologicalSpace F] (H : C(ℝ × E, F)) (s : Simplex m E) :
    simplexFace (prismSimplex H s (Fin.last m)) (Fin.last (m + 1)) =
      pushSimplex (homotopyAt H 0) s := by
  ext t
  change H (prismTime m (Fin.last m) (_root_.stdSimplex.map (Fin.last (m + 1)).succAbove t),
      s (_root_.stdSimplex.map (prismCollapse (Fin.last m))
        (_root_.stdSimplex.map (Fin.last (m + 1)).succAbove t))) =
    H (0, s t)
  apply congrArg H
  apply congrArg₂ Prod.mk
  · rw [prismTime_comp_face]
    apply Finset.sum_eq_zero
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_last,
      Fin.succAbove_last, Fin.val_castSucc] at hk
    omega
  · apply congrArg s
    rw [_root_.stdSimplex.map_comp_apply]
    have hcomp : prismCollapse (Fin.last m) ∘ (Fin.last (m + 1)).succAbove = id := by
      funext k; apply Fin.ext
      simp only [Function.comp_apply, prismCollapse, Fin.succAbove_last, Fin.val_castSucc,
        Fin.val_last, id_eq]
      have hk : k.val ≤ m := Nat.le_of_lt_succ k.isLt
      simp [hk]
    rw [hcomp, _root_.stdSimplex.map_id_apply]

/-- Interior diagonal face cancellation: face `r.succ` of `prismSimplex H s r.castSucc` equals
face `r.succ` of `prismSimplex H s r.succ`. -/
lemma simplexFace_prismSimplex_diag {m : ℕ} {E F : Type*}
    [TopologicalSpace E] [TopologicalSpace F] (H : C(ℝ × E, F)) (s : Simplex (m + 1) E)
    (r : Fin (m + 1)) :
    simplexFace (prismSimplex H s r.castSucc) r.succ.castSucc =
      simplexFace (prismSimplex H s r.succ) r.succ.castSucc := by
  ext t
  change H (prismTime (m + 1) r.castSucc (_root_.stdSimplex.map r.succ.castSucc.succAbove t),
      s (_root_.stdSimplex.map (prismCollapse r.castSucc)
        (_root_.stdSimplex.map r.succ.castSucc.succAbove t))) =
    H (prismTime (m + 1) r.succ (_root_.stdSimplex.map r.succ.castSucc.succAbove t),
      s (_root_.stdSimplex.map (prismCollapse r.succ)
        (_root_.stdSimplex.map r.succ.castSucc.succAbove t)))
  apply congrArg H
  apply congrArg₂ Prod.mk
  · rw [prismTime_comp_face, prismTime_comp_face]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [Fin.val_castSucc, Fin.val_succ, succAbove_val]
    split_ifs <;> omega
  · apply congrArg s
    rw [_root_.stdSimplex.map_comp_apply, _root_.stdSimplex.map_comp_apply]
    congr 1
    funext k
    apply Fin.ext
    simp only [Function.comp_apply, prismCollapse_val, succAbove_val, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> omega

/-- Side faces (`i < p`): face `i.castSucc` of `prismSimplex H s q.succ` equals
`prismSimplex H (simplexFace s i) q` when `i.val ≤ q.val`. -/
lemma simplexFace_prismSimplex_lt {m : ℕ} {E F : Type*}
    [TopologicalSpace E] [TopologicalSpace F] (H : C(ℝ × E, F)) (s : Simplex (m + 1) E)
    (i : Fin (m + 2)) (q : Fin (m + 1)) (h : i.val ≤ q.val) :
    simplexFace (prismSimplex H s q.succ) i.castSucc =
      prismSimplex H (simplexFace s i) q := by
  ext t
  change H (prismTime (m + 1) q.succ (_root_.stdSimplex.map i.castSucc.succAbove t),
      s (_root_.stdSimplex.map (prismCollapse q.succ)
        (_root_.stdSimplex.map i.castSucc.succAbove t))) =
    H (prismTime m q t,
      s (_root_.stdSimplex.map i.succAbove (_root_.stdSimplex.map (prismCollapse q) t)))
  apply congrArg H
  apply congrArg₂ Prod.mk
  · rw [prismTime_comp_face]
    simp only [prismTime, ContinuousMap.coe_mk]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [Fin.val_succ, succAbove_val, Fin.val_castSucc]
    split_ifs <;> omega
  · apply congrArg s
    rw [_root_.stdSimplex.map_comp_apply, _root_.stdSimplex.map_comp_apply]
    congr 1
    funext k
    apply Fin.ext
    simp only [Function.comp_apply, prismCollapse_val, succAbove_val, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> omega

/-- Side faces (`i > p + 1`): face `j.succ` of `prismSimplex H s p.castSucc` equals
`prismSimplex H (simplexFace s j) p` when `p.val < j.val`. -/
lemma simplexFace_prismSimplex_gt {m : ℕ} {E F : Type*}
    [TopologicalSpace E] [TopologicalSpace F] (H : C(ℝ × E, F)) (s : Simplex (m + 1) E)
    (p : Fin (m + 1)) (j : Fin (m + 2)) (h : p.val < j.val) :
    simplexFace (prismSimplex H s p.castSucc) j.succ =
      prismSimplex H (simplexFace s j) p := by
  ext t
  change H (prismTime (m + 1) p.castSucc (_root_.stdSimplex.map j.succ.succAbove t),
      s (_root_.stdSimplex.map (prismCollapse p.castSucc)
        (_root_.stdSimplex.map j.succ.succAbove t))) =
    H (prismTime m p t,
      s (_root_.stdSimplex.map j.succAbove (_root_.stdSimplex.map (prismCollapse p) t)))
  apply congrArg H
  apply congrArg₂ Prod.mk
  · rw [prismTime_comp_face]
    simp only [prismTime, ContinuousMap.coe_mk]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [Fin.val_castSucc, succAbove_val, Fin.val_succ]
    split_ifs <;> omega
  · apply congrArg s
    rw [_root_.stdSimplex.map_comp_apply, _root_.stdSimplex.map_comp_apply]
    congr 1
    funext k
    apply Fin.ext
    simp only [Function.comp_apply, prismCollapse_val, succAbove_val, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> omega

/-! ### Chain Homotopy Formula: `∂ P + P ∂ = H₁# - H₀#` -/

/-- Degree `0` chain homotopy formula: `∂₀ (P₀ c) = H₁# c - H₀# c`. -/
theorem boundary_prism_zero {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (H : C(ℝ × E, F)) (c : Chain 0 E) :
    boundary 0 (prism H c) = pushChain (homotopyAt H 1) c - pushChain (homotopyAt H 0) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]; abel
  | single s q =>
    have hq : Finsupp.single s q = q • Finsupp.single s (1 : ℚ) := by simp [Finsupp.smul_single]
    rw [hq, map_smul, map_smul, map_smul, map_smul, ← smul_sub]
    congr 1
    rw [prism_single, Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, boundary, Finsupp.linearCombination_single, one_smul,
      pushChain_single]
    rw [Fin.sum_univ_two]
    simp only [Fin.isValue, Fin.val_zero, pow_zero, Fin.val_one, pow_one]
    have h0 : simplexFace (prismSimplex H s 0) 0 = pushSimplex (homotopyAt H 1) s :=
      simplexFace_prismSimplex_zero_zero H s
    have h1 : simplexFace (prismSimplex H s 0) 1 = pushSimplex (homotopyAt H 0) s :=
      simplexFace_prismSimplex_last_last H s
    rw [h0, h1, Finsupp.single_neg, ← sub_eq_add_neg]

/-- General degree `m + 1` chain homotopy formula on a single simplex:
`∂_{m+1} (P_{m+1} s) + P_m (∂_m s) = H₁# s - H₀# s`. -/
lemma boundary_prism_add_prism_boundary_single {m : ℕ} {E F : Type*}
    [TopologicalSpace E] [TopologicalSpace F] (H : C(ℝ × E, F)) (s : Simplex (m + 1) E) :
    boundary (m + 1) (prism H (Finsupp.single s (1 : ℚ))) +
      prism H (boundary m (Finsupp.single s (1 : ℚ))) =
    pushChain (homotopyAt H 1) (Finsupp.single s (1 : ℚ)) -
      pushChain (homotopyAt H 0) (Finsupp.single s (1 : ℚ)) := by
  -- Expand ∂ (P s) into a double sum over (p, i) : Fin (m + 2) × Fin (m + 3)
  have hbdP :
      boundary (m + 1) (prism H (Finsupp.single s (1 : ℚ))) =
        ∑ p : Fin (m + 2), ∑ i : Fin (m + 3),
          Finsupp.single (simplexFace (prismSimplex H s p) i) ((-1 : ℚ) ^ (p.val + i.val)) := by
    rw [prism_single, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hs : Finsupp.single (prismSimplex H s p) ((-1 : ℚ) ^ p.val) =
        ((-1 : ℚ) ^ p.val) • Finsupp.single (prismSimplex H s p) (1 : ℚ) := by
      simp [Finsupp.smul_single]
    rw [hs, map_smul]
    simp only [boundary, Finsupp.linearCombination_single, one_smul, Finset.smul_sum,
      Finsupp.smul_single, smul_eq_mul, pow_add]
  -- Expand P (∂ s) into a double sum over (j, q) : Fin (m + 2) × Fin (m + 1)
  have hPbd :
      prism H (boundary m (Finsupp.single s (1 : ℚ))) =
        ∑ j : Fin (m + 2), ∑ q : Fin (m + 1),
          Finsupp.single (prismSimplex H (simplexFace s j) q) ((-1 : ℚ) ^ (j.val + q.val)) := by
    have hb : boundary m (Finsupp.single s (1 : ℚ)) =
        ∑ j : Fin (m + 2), Finsupp.single (simplexFace s j) ((-1 : ℚ) ^ j.val) := by
      simp [boundary]
    rw [hb, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hs : Finsupp.single (simplexFace s j) ((-1 : ℚ) ^ j.val) =
        ((-1 : ℚ) ^ j.val) • Finsupp.single (simplexFace s j) (1 : ℚ) := by
      simp [Finsupp.smul_single]
    rw [hs, map_smul, prism_single, Finset.smul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finsupp.smul_single, smul_eq_mul, pow_add]
  rw [hbdP, hPbd, pushChain_single, pushChain_single]
  -- Split each inner sum ∑ i : Fin (m + 3) into 4 disjoint parts:
  --   i < p,  i = p,  i = p + 1,  i > p + 1
  let Fterm : Fin (m + 2) × Fin (m + 3) → Chain (m + 1) F := fun pi =>
    Finsupp.single (simplexFace (prismSimplex H s pi.1) pi.2) ((-1 : ℚ) ^ (pi.1.val + pi.2.val))
  let Gterm : Fin (m + 2) × Fin (m + 1) → Chain (m + 1) F := fun jq =>
    Finsupp.single (prismSimplex H (simplexFace s jq.1) jq.2) ((-1 : ℚ) ^ (jq.1.val + jq.2.val))
  have hFprod :
      (∑ p : Fin (m + 2), ∑ i : Fin (m + 3), Fterm (p, i)) =
        ∑ pi : Fin (m + 2) × Fin (m + 3), Fterm pi := by
    rw [Fintype.sum_prod_type]
  have hGprod :
      (∑ j : Fin (m + 2), ∑ q : Fin (m + 1), Gterm (j, q)) =
        ∑ jq : Fin (m + 2) × Fin (m + 1), Gterm jq := by
    rw [Fintype.sum_prod_type]
  change (∑ p, ∑ i, Fterm (p, i)) + (∑ j, ∑ q, Gterm (j, q)) = _
  rw [hFprod, hGprod]
  -- Partition Fin (m + 2) × Fin (m + 3) into:
  --   A_lt   : i < p
  --   A_eq   : i = p
  --   A_succ : i = p + 1
  --   A_gt   : p + 1 < i
  let U : Finset (Fin (m + 2) × Fin (m + 3)) := Finset.univ
  have hsplit1 :
      ∑ pi ∈ U, Fterm pi =
        (∑ pi ∈ U.filter (fun pi => pi.2.val < pi.1.val), Fterm pi) +
        (∑ pi ∈ U.filter (fun pi => pi.2.val = pi.1.val), Fterm pi) +
        (∑ pi ∈ U.filter (fun pi => pi.2.val = pi.1.val + 1), Fterm pi) +
        (∑ pi ∈ U.filter (fun pi => pi.1.val + 1 < pi.2.val), Fterm pi) := by
    have h1 := (Finset.sum_filter_add_sum_filter_not U (fun pi => pi.2.val < pi.1.val) Fterm).symm
    have h2 := (Finset.sum_filter_add_sum_filter_not
      (U.filter fun pi => ¬ pi.2.val < pi.1.val) (fun pi => pi.2.val = pi.1.val) Fterm).symm
    have h3 := (Finset.sum_filter_add_sum_filter_not
      ((U.filter fun pi => ¬ pi.2.val < pi.1.val).filter fun pi => ¬ pi.2.val = pi.1.val)
      (fun pi => pi.2.val = pi.1.val + 1) Fterm).symm
    have hf2 : ((U.filter fun pi => ¬ pi.2.val < pi.1.val).filter fun pi => pi.2.val = pi.1.val) =
        U.filter (fun pi => pi.2.val = pi.1.val) := by
      ext pi; simp only [Finset.mem_filter, U, Finset.mem_univ, true_and]; omega
    have hf3 : (((U.filter fun pi => ¬ pi.2.val < pi.1.val).filter fun pi => ¬ pi.2.val = pi.1.val).filter
        fun pi => pi.2.val = pi.1.val + 1) = U.filter (fun pi => pi.2.val = pi.1.val + 1) := by
      ext pi; simp only [Finset.mem_filter, U, Finset.mem_univ, true_and]; omega
    have hf4 : (((U.filter fun pi => ¬ pi.2.val < pi.1.val).filter fun pi => ¬ pi.2.val = pi.1.val).filter
        fun pi => ¬ pi.2.val = pi.1.val + 1) = U.filter (fun pi => pi.1.val + 1 < pi.2.val) := by
      ext pi; simp only [Finset.mem_filter, U, Finset.mem_univ, true_and]; omega
    rw [h1, h2, h3, hf2, hf3, hf4]
    abel
  -- Partition Fin (m + 2) × Fin (m + 1) into G_le (j ≤ q) and G_gt (q < j)
  let V : Finset (Fin (m + 2) × Fin (m + 1)) := Finset.univ
  have hsplitG :
      ∑ jq ∈ V, Gterm jq =
        (∑ jq ∈ V.filter (fun jq => jq.1.val ≤ jq.2.val), Gterm jq) +
        (∑ jq ∈ V.filter (fun jq => jq.2.val < jq.1.val), Gterm jq) := by
    have h1 := (Finset.sum_filter_add_sum_filter_not V (fun jq => jq.1.val ≤ jq.2.val) Gterm).symm
    have h2 : V.filter (fun jq => ¬ jq.1.val ≤ jq.2.val) = V.filter (fun jq => jq.2.val < jq.1.val) := by
      ext jq; simp only [Finset.mem_filter, not_le]
    rw [h1, h2]
  -- 1. Cancel A_lt + G_le = 0
  have hcancel_lt :
      (∑ pi ∈ U.filter (fun pi => pi.2.val < pi.1.val), Fterm pi) =
        - ∑ jq ∈ V.filter (fun jq => jq.1.val ≤ jq.2.val), Gterm jq := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij
      (fun pi hpi =>
        (⟨pi.2.val, by have hlt := (Finset.mem_filter.mp hpi).2; have h1 := pi.1.isLt; omega⟩,
         ⟨pi.1.val - 1, by have hlt := (Finset.mem_filter.mp hpi).2; have h1 := pi.1.isLt; omega⟩))
      ?_ ?_ ?_ ?_
    · intro pi hpi
      have hlt := (Finset.mem_filter.mp hpi).2
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩; dsimp; omega
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := (Finset.mem_filter.mp hp₁).2
      have h2 := (Finset.mem_filter.mp hp₂).2
      have ha : p₁.2.val = p₂.2.val := congrArg (fun x => x.1.val) heq
      have hb : p₁.1.val - 1 = p₂.1.val - 1 := congrArg (fun x => x.2.val) heq
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext ha)
    · intro jq hjq
      have hle := (Finset.mem_filter.mp hjq).2
      refine ⟨(jq.2.succ, jq.1.castSucc), ?_, ?_⟩
      · rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        simp only [Fin.val_castSucc, Fin.val_succ]; omega
      · ext <;> simp
    · intro pi hpi
      have hlt := (Finset.mem_filter.mp hpi).2
      have h1 := pi.1.isLt
      let i' : Fin (m + 2) := ⟨pi.2.val, by omega⟩
      let q' : Fin (m + 1) := ⟨pi.1.val - 1, by omega⟩
      have hp_eq : pi.1 = q'.succ := Fin.ext (by dsimp [q']; omega)
      have hi_eq : pi.2 = i'.castSucc := Fin.ext rfl
      have hface := simplexFace_prismSimplex_lt H s i' q' (by dsimp [i', q']; omega)
      change Finsupp.single (simplexFace (prismSimplex H s pi.1) pi.2) ((-1 : ℚ) ^ (pi.1.val + pi.2.val)) =
        - Finsupp.single (prismSimplex H (simplexFace s i') q') ((-1 : ℚ) ^ (i'.val + q'.val))
      rw [hp_eq, hi_eq, hface, ← Finsupp.single_neg]
      congr 1
      have hval : q'.succ.val + i'.castSucc.val = (i'.val + q'.val) + 1 := by
        simp only [Fin.val_succ, Fin.val_castSucc]; omega
      rw [hval, pow_succ]
      ring
  -- 2. Cancel A_gt + G_gt = 0
  have hcancel_gt :
      (∑ pi ∈ U.filter (fun pi => pi.1.val + 1 < pi.2.val), Fterm pi) =
        - ∑ jq ∈ V.filter (fun jq => jq.2.val < jq.1.val), Gterm jq := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij
      (fun pi hpi =>
        (⟨pi.2.val - 1, by have hlt := (Finset.mem_filter.mp hpi).2; have h2 := pi.2.isLt; omega⟩,
         ⟨pi.1.val, by have hlt := (Finset.mem_filter.mp hpi).2; have h2 := pi.2.isLt; omega⟩))
      ?_ ?_ ?_ ?_
    · intro pi hpi
      have hlt := (Finset.mem_filter.mp hpi).2
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩; dsimp; omega
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := (Finset.mem_filter.mp hp₁).2
      have h2 := (Finset.mem_filter.mp hp₂).2
      have ha : p₁.2.val - 1 = p₂.2.val - 1 := congrArg (fun x => x.1.val) heq
      have hb : p₁.1.val = p₂.1.val := congrArg (fun x => x.2.val) heq
      exact Prod.ext (Fin.ext hb) (Fin.ext (by omega))
    · intro jq hjq
      have hlt := (Finset.mem_filter.mp hjq).2
      refine ⟨(jq.2.castSucc, jq.1.succ), ?_, ?_⟩
      · rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        simp only [Fin.val_castSucc, Fin.val_succ]; omega
      · ext <;> simp
    · intro pi hpi
      have hlt := (Finset.mem_filter.mp hpi).2
      have h2 := pi.2.isLt
      let j' : Fin (m + 2) := ⟨pi.2.val - 1, by omega⟩
      let p' : Fin (m + 1) := ⟨pi.1.val, by omega⟩
      have hp_eq : pi.1 = p'.castSucc := Fin.ext rfl
      have hi_eq : pi.2 = j'.succ := Fin.ext (by dsimp [j']; omega)
      have hface := simplexFace_prismSimplex_gt H s p' j' (by dsimp [p', j']; omega)
      change Finsupp.single (simplexFace (prismSimplex H s pi.1) pi.2) ((-1 : ℚ) ^ (pi.1.val + pi.2.val)) =
        - Finsupp.single (prismSimplex H (simplexFace s j') p') ((-1 : ℚ) ^ (j'.val + p'.val))
      rw [hp_eq, hi_eq, hface, ← Finsupp.single_neg]
      congr 1
      have hval : p'.castSucc.val + j'.succ.val = (j'.val + p'.val) + 1 := by
        simp only [Fin.val_castSucc, Fin.val_succ]; omega
      rw [hval, pow_succ]
      ring
  -- 3. Telescope A_eq + A_succ = H₁# s - H₀# s
  have hAeq :
      ∑ pi ∈ U.filter (fun pi => pi.2.val = pi.1.val), Fterm pi =
        ∑ p : Fin (m + 2), Fterm (p, p.castSucc) := by
    refine Finset.sum_bij (fun pi _ => pi.1) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro p₁ hp₁ p₂ hp₂ h1
      have e1 := (Finset.mem_filter.mp hp₁).2
      have e2 := (Finset.mem_filter.mp hp₂).2
      exact Prod.ext h1 (Fin.ext (by rw [e1, e2, h1]))
    · intro p _
      exact ⟨(p, p.castSucc), by simp [U], rfl⟩
    · intro pi hpi
      have e := (Finset.mem_filter.mp hpi).2
      exact congrArg Fterm (Prod.ext rfl (Fin.ext e))
  have hAsucc :
      ∑ pi ∈ U.filter (fun pi => pi.2.val = pi.1.val + 1), Fterm pi =
        ∑ p : Fin (m + 2), Fterm (p, p.succ) := by
    refine Finset.sum_bij (fun pi _ => pi.1) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro p₁ hp₁ p₂ hp₂ h1
      have e1 := (Finset.mem_filter.mp hp₁).2
      have e2 := (Finset.mem_filter.mp hp₂).2
      exact Prod.ext h1 (Fin.ext (by rw [e1, e2, h1]))
    · intro p _
      exact ⟨(p, p.succ), by simp [U], rfl⟩
    · intro pi hpi
      have e := (Finset.mem_filter.mp hpi).2
      exact congrArg Fterm (Prod.ext rfl (Fin.ext e))
  have hdiag :
      (∑ p : Fin (m + 2), Fterm (p, p.castSucc)) + (∑ p : Fin (m + 2), Fterm (p, p.succ)) =
        Finsupp.single (pushSimplex (homotopyAt H 1) s) (1 : ℚ) -
          Finsupp.single (pushSimplex (homotopyAt H 0) s) (1 : ℚ) := by
    rw [Fin.sum_univ_succ (f := fun p : Fin (m + 2) => Fterm (p, p.castSucc)),
      Fin.sum_univ_castSucc (f := fun p : Fin (m + 2) => Fterm (p, p.succ))]
    have hcancel_mid :
        (∑ r : Fin (m + 1), Fterm (r.succ, r.succ.castSucc)) +
        (∑ r : Fin (m + 1), Fterm (r.castSucc, r.castSucc.succ)) = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun r _ => ?_
      have heq_idx : r.castSucc.succ = r.succ.castSucc := Fin.ext rfl
      simp only [Fterm, heq_idx, ← simplexFace_prismSimplex_diag H s r]
      rw [← Finsupp.single_add]
      have hsign : (-1 : ℚ) ^ (r.succ.val + r.succ.castSucc.val) +
          (-1 : ℚ) ^ (r.castSucc.val + r.succ.castSucc.val) = 0 := by
        simp only [Fin.val_succ, Fin.val_castSucc]
        have h1 : (r.val + 1) + (r.val + 1) = (r.val + (r.val + 1)) + 1 := by omega
        rw [h1, pow_succ]; ring
      rw [hsign, Finsupp.single_zero]
    have h00 : Fterm (0, (0 : Fin (m + 2)).castSucc) =
        Finsupp.single (pushSimplex (homotopyAt H 1) s) (1 : ℚ) := by
      simp only [Fterm, Fin.castSucc_zero, Fin.val_zero, add_zero, pow_zero]
      rw [simplexFace_prismSimplex_zero_zero H s]
    have hll : Fterm (Fin.last (m + 1), (Fin.last (m + 1)).succ) =
        - Finsupp.single (pushSimplex (homotopyAt H 0) s) (1 : ℚ) := by
      have hls : (Fin.last (m + 1)).succ = Fin.last (m + 2) := Fin.ext rfl
      simp only [Fterm, hls, simplexFace_prismSimplex_last_last H s, ← Finsupp.single_neg]
      congr 1
      simp only [Fin.val_last]
      have hodd : (m + 1) + (m + 2) = 2 * (m + 1) + 1 := by omega
      rw [hodd, pow_succ, pow_mul]
      norm_num
    rw [h00, hll]
    calc
      (Finsupp.single (pushSimplex (homotopyAt H 1) s) 1 +
          ∑ r : Fin (m + 1), Fterm (r.succ, r.succ.castSucc)) +
        ((∑ r : Fin (m + 1), Fterm (r.castSucc, r.castSucc.succ)) +
          -Finsupp.single (pushSimplex (homotopyAt H 0) s) 1)
          = (Finsupp.single (pushSimplex (homotopyAt H 1) s) 1 -
              Finsupp.single (pushSimplex (homotopyAt H 0) s) 1) +
            ((∑ r : Fin (m + 1), Fterm (r.succ, r.succ.castSucc)) +
              (∑ r : Fin (m + 1), Fterm (r.castSucc, r.castSucc.succ))) := by abel
      _ = Finsupp.single (pushSimplex (homotopyAt H 1) s) 1 -
            Finsupp.single (pushSimplex (homotopyAt H 0) s) 1 := by rw [hcancel_mid, add_zero]
  change (∑ pi ∈ U, Fterm pi) + (∑ jq ∈ V, Gterm jq) = _
  rw [hsplit1, hsplitG, hcancel_lt, hcancel_gt, hAeq, hAsucc]
  calc
    ((-∑ jq ∈ V.filter (fun jq => jq.1.val ≤ jq.2.val), Gterm jq) +
      (∑ p : Fin (m + 2), Fterm (p, p.castSucc)) +
      (∑ p : Fin (m + 2), Fterm (p, p.succ)) +
      (-∑ jq ∈ V.filter (fun jq => jq.2.val < jq.1.val), Gterm jq)) +
      ((∑ jq ∈ V.filter (fun jq => jq.1.val ≤ jq.2.val), Gterm jq) +
        (∑ jq ∈ V.filter (fun jq => jq.2.val < jq.1.val), Gterm jq))
        = (∑ p : Fin (m + 2), Fterm (p, p.castSucc)) +
            (∑ p : Fin (m + 2), Fterm (p, p.succ)) := by abel
    _ = Finsupp.single (pushSimplex (homotopyAt H 1) s) 1 -
          Finsupp.single (pushSimplex (homotopyAt H 0) s) 1 := hdiag

/-- General chain homotopy identity for all chains in degree `m + 1`:
`∂_{m+1} (P_{m+1} c) + P_m (∂_m c) = H₁# c - H₀# c`. -/
theorem boundary_prism_add_prism_boundary {m : ℕ} {E F : Type*}
    [TopologicalSpace E] [TopologicalSpace F] (H : C(ℝ × E, F)) (c : Chain (m + 1) E) :
    boundary (m + 1) (prism H c) + prism H (boundary m c) =
      pushChain (homotopyAt H 1) c - pushChain (homotopyAt H 0) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add]
    calc
      (boundary (m + 1) (prism H a) + boundary (m + 1) (prism H b)) +
        (prism H (boundary m a) + prism H (boundary m b))
          = (boundary (m + 1) (prism H a) + prism H (boundary m a)) +
            (boundary (m + 1) (prism H b) + prism H (boundary m b)) := by abel
      _ = (pushChain (homotopyAt H 1) a - pushChain (homotopyAt H 0) a) +
          (pushChain (homotopyAt H 1) b - pushChain (homotopyAt H 0) b) := by rw [ha, hb]
      _ = (pushChain (homotopyAt H 1) a + pushChain (homotopyAt H 1) b) -
          (pushChain (homotopyAt H 0) a + pushChain (homotopyAt H 0) b) := by abel
  | single s q =>
    have hq : Finsupp.single s q = q • Finsupp.single s (1 : ℚ) := by simp [Finsupp.smul_single]
    rw [hq, map_smul, map_smul, map_smul, map_smul, map_smul, map_smul, ← smul_add, ← smul_sub,
      boundary_prism_add_prism_boundary_single]

/-- On any cycle `c` of degree `k` (including `k = 0`), `∂_k (P_k c) = H₁# c - H₀# c`. -/
theorem boundary_prism_of_isCycle {k : ℕ} {E F : Type*}
    [TopologicalSpace E] [TopologicalSpace F] (H : C(ℝ × E, F))
    {c : Chain k E} (hc : IsCycle c) :
    boundary k (prism H c) = pushChain (homotopyAt H 1) c - pushChain (homotopyAt H 0) c := by
  cases k with
  | zero => exact boundary_prism_zero H c
  | succ m =>
    have h0 : boundary m c = 0 := hc
    have h := boundary_prism_add_prism_boundary H c
    rw [h0, map_zero, add_zero] at h
    exact h

/-! ### Support & Smoothness Preservation of the Prism Operator -/

theorem chainIn_prism {m : ℕ} {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {X : Set E} {Y : Set F} (H : C(ℝ × E, F))
    (hH : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ X, H (t, x) ∈ Y)
    {c : Chain m E} (hc : ChainIn X c) : ChainIn Y (prism H c) := by
  intro s hs t
  have hmem : prism H c ∈ Finsupp.supported ℚ ℚ {u : Simplex (m + 1) F | ∀ x, u x ∈ Y} := by
    unfold prism
    rw [Finsupp.linearCombination_apply]
    refine Submodule.finsuppSum_mem _ _ _ _ fun u hu => ?_
    refine Submodule.smul_mem _ _ ?_
    refine Submodule.sum_mem _ fun p _ => ?_
    refine Finsupp.single_mem_supported ℚ _ ?_
    intro x
    exact hH (prismTime m p x) (prismTime_mem_Icc p x)
      (u (prismSpace m p x)) (hc u hu (prismSpace m p x))
  rw [Finsupp.mem_supported] at hmem
  exact hmem (Finsupp.mem_support_iff.mpr hs) t

/-- Linear affine coordinate formula for `prismTime m p`. -/
def prismTimeAff (m : ℕ) (p : Fin (m + 1)) (u : Param (m + 1)) : ℝ :=
  ∑ l : Fin (m + 1) with p.val ≤ l.val, u l

/-- Linear affine coordinate formula for `prismSpace m p`. -/
def prismSpaceAff (m : ℕ) (p : Fin (m + 1)) (u : Param (m + 1)) : Param m :=
  fun a => ∑ l : Fin (m + 1) with prismCollapse p l.succ = a.succ, u l

lemma contDiff_prismTimeAff (m : ℕ) (p : Fin (m + 1)) (r : ℕ) :
    ContDiff ℝ r (prismTimeAff m p) :=
  ContDiff.sum fun l _ => contDiff_apply ℝ ℝ l

lemma contDiff_prismSpaceAff (m : ℕ) (p : Fin (m + 1)) (r : ℕ) :
    ContDiff ℝ r (prismSpaceAff m p) := by
  rw [contDiff_pi]
  intro a
  exact ContDiff.sum fun l _ => contDiff_apply ℝ ℝ l

lemma prismTimeAff_bary (m : ℕ) (p : Fin (m + 1)) (t : BarySimplex (m + 1)) :
    prismTimeAff m p (fun l => t.val l.succ) = prismTime m p t := by
  simp only [prismTimeAff, prismTime, ContinuousMap.coe_mk]
  refine Finset.sum_bij (fun l _ => l.succ) ?_ ?_ ?_ ?_
  · intro l hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ] at hl ⊢
    omega
  · intro l₁ _ l₂ _ h; exact Fin.succ_injective _ h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hne : j ≠ 0 := fun h0 => by subst h0; simp at hj
    refine ⟨j.pred hne, ?_, Fin.succ_pred j hne⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_pred]
    omega
  · intro _ _; rfl

lemma prismSpaceAff_bary (m : ℕ) (p : Fin (m + 1)) (t : BarySimplex (m + 1)) :
    prismSpaceAff m p (fun l => t.val l.succ) =
      fun a : Fin m => (prismSpace m p t).val a.succ := by
  funext a
  simp only [prismSpaceAff, prismSpace, ContinuousMap.coe_mk]
  change (∑ l : Fin (m + 1) with prismCollapse p l.succ = a.succ, t.val l.succ) =
    (FunOnFinite.linearMap ℝ ℝ (prismCollapse p) t.val) a.succ
  rw [FunOnFinite.linearMap_apply_apply]
  refine Finset.sum_bij (fun l _ => l.succ) ?_ ?_ ?_ ?_
  · intro l hl; simpa using hl
  · intro l₁ _ l₂ _ h; exact Fin.succ_injective _ h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hne : j ≠ 0 := by
      intro h0; subst h0
      have h0c : prismCollapse p (0 : Fin (m + 2)) = 0 := by
        apply Fin.ext; simp [prismCollapse]
      rw [h0c] at hj
      exact Fin.succ_ne_zero a hj.symm
    refine ⟨j.pred hne, ?_, Fin.succ_pred j hne⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.succ_pred]
    exact hj
  · intro _ _; rfl

theorem isSmoothSimplex_prismSimplex {m : ℕ} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : C(ℝ × E, F)} (hH : ∀ r : ℕ, ContDiff ℝ r H)
    {s : Simplex m E} (hs : IsSmoothSimplex s) (p : Fin (m + 1)) :
    IsSmoothSimplex (prismSimplex H s p) := by
  obtain ⟨g, hg, hgs⟩ := hs
  refine ⟨fun u => H (prismTimeAff m p u, g (prismSpaceAff m p u)), ?_, ?_⟩
  · intro r
    exact (hH r).comp ((contDiff_prismTimeAff m p r).prodMk ((hg r).comp (contDiff_prismSpaceAff m p r)))
  · intro t
    change H (prismTimeAff m p (fun l => t.val l.succ),
        g (prismSpaceAff m p (fun l => t.val l.succ))) =
      H (prismTime m p t, s (prismSpace m p t))
    rw [prismTimeAff_bary, prismSpaceAff_bary, hgs]

theorem isSmoothChain_prism {m : ℕ} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : C(ℝ × E, F)} (hH : ∀ r : ℕ, ContDiff ℝ r H)
    {c : Chain m E} (hc : IsSmoothChain c) : IsSmoothChain (prism H c) := by
  rw [← mem_smoothChains_iff]
  unfold prism
  rw [Finsupp.linearCombination_apply]
  refine Submodule.finsuppSum_mem _ _ _ _ fun s hs => ?_
  refine Submodule.smul_mem _ _ ?_
  refine Submodule.sum_mem _ fun p _ => ?_
  exact Finsupp.single_mem_supported ℚ _ (isSmoothSimplex_prismSimplex hH (hc s hs) p)

/-- **Smooth Homotopy Invariance of Off-Diagonal Periods:**
If `H : ℝ × HSpace n → HSpace n` is a smooth homotopy mapping `[0, 1] × X` into a smooth
projective variety `X`, then for every smooth `2k`-cycle `c` in `X` and every
`OffDiagonalTest X d k ω`, the pushed-forward cycles `H₁# c` and `H₀# c` have equal periods. -/
theorem period_eq_of_smooth_homotopy {n d k : ℕ} {X : Set (HSpace n)}
    (hX : SmoothProj n d X)
    {ω : AmbientForm (HSpace n) (2 * k)} (hω : OffDiagonalTest X d k ω)
    (H : C(ℝ × HSpace n, HSpace n)) (hH_smooth : ∀ r : ℕ, ContDiff ℝ r H)
    (hHX : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ X, H (t, x) ∈ X)
    {c : Chain (2 * k) (HSpace n)} (hcX : ChainIn X c) (hcS : IsSmoothChain c)
    (hcCyc : IsCycle c) :
    period ω (pushChain (homotopyAt H 1) c) = period ω (pushChain (homotopyAt H 0) c) :=
  period_eq_of_smooth_homologous hX hω
    (chainIn_prism H hHX hcX)
    (isSmoothChain_prism hH_smooth hcS)
    (boundary_prism_of_isCycle H hcCyc)

end SmoothPrism


/-! ## Barycentric subdivision

Conventions (see PLAN.md): vertex tuples `v`, affine simplex `affSimplex v` with weight `t j` on
vertex `v j`; face `i` drops vertex `i` with sign `(-1)^i`, exactly as `boundary`; the cone puts the
apex at vertex `0`; `sdV (k+1) [v] = cone (bary v) (sdV k (∂ [v]))`; `sdChain s = s_# (sdV [e_0..e_k])`.
Main results: `boundary_sdChain`, `isSmoothChain_sdChain`, `chainIn_sdChain`, `sdChain_iterate_mesh`,
`tendsto_sd_mesh`. -/

section Subdivision

/-- The affine map `BarySimplex k → BarySimplex N` sending vertex `j` to `v j`. -/
noncomputable def affSimplexFun {k N : ℕ} (v : Fin (k + 1) → BarySimplex N) (t : BarySimplex k) :
    BarySimplex N :=
  ⟨fun i => ∑ j, t.val j * (v j).val i, by
    refine ⟨fun i => Finset.sum_nonneg fun j _ => mul_nonneg (t.property.1 j) ((v j).property.1 i), ?_⟩
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, (v _).property.2, mul_one]
    exact t.property.2⟩

lemma affSimplexFun_val {k N : ℕ} (v : Fin (k + 1) → BarySimplex N) (t : BarySimplex k)
    (i : Fin (N + 1)) : (affSimplexFun v t).val i = ∑ j, t.val j * (v j).val i := rfl

lemma continuous_affSimplexFun {k N : ℕ} (v : Fin (k + 1) → BarySimplex N) :
    Continuous (affSimplexFun v) := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  exact continuous_finsetSum _ fun j _ =>
    ((continuous_apply j).comp continuous_subtype_val).mul continuous_const

/-- The affine simplex with vertices `v`, as a continuous map. -/
noncomputable def affSimplex {k N : ℕ} (v : Fin (k + 1) → BarySimplex N) :
    C(BarySimplex k, BarySimplex N) :=
  ⟨affSimplexFun v, continuous_affSimplexFun v⟩

lemma affSimplex_apply {k N : ℕ} (v : Fin (k + 1) → BarySimplex N) (t : BarySimplex k) :
    affSimplex v t = affSimplexFun v t := rfl

lemma affSimplexFun_map {k m N : ℕ} (v : Fin (m + 1) → BarySimplex N) (f : Fin (k + 1) → Fin (m + 1))
    (t : BarySimplex k) :
    affSimplexFun v (_root_.stdSimplex.map f t) = affSimplexFun (v ∘ f) t := by
  apply Subtype.ext
  funext i
  have hmap : ∀ c, (_root_.stdSimplex.map f t).val c = ∑ j with f j = c, t.val j := fun c => by
    change (FunOnFinite.linearMap ℝ ℝ f t.val) c = _
    rw [FunOnFinite.linearMap_apply_apply]
  simp only [affSimplexFun_val, Function.comp_apply, hmap, Finset.sum_mul]
  rw [← Finset.sum_fiberwise Finset.univ f (fun j => t.val j * (v (f j)).val i)]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j hj => ?_
  rw [(Finset.mem_filter.mp hj).2]

lemma affSimplexFun_vertex {k N : ℕ} (v : Fin (k + 1) → BarySimplex N) (j : Fin (k + 1)) :
    affSimplexFun v (_root_.stdSimplex.vertex j) = v j := by
  apply Subtype.ext
  funext i
  simp [affSimplexFun_val, Pi.single_apply]

/-- The vertices of the standard simplex. -/
noncomputable def idVerts (k : ℕ) : Fin (k + 1) → BarySimplex k :=
  fun j => _root_.stdSimplex.vertex j

lemma affSimplexFun_idVerts {k : ℕ} (t : BarySimplex k) : affSimplexFun (idVerts k) t = t := by
  apply Subtype.ext
  funext i
  simp [affSimplexFun_val, idVerts, Pi.single_apply]

lemma affSimplexFun_comp {k m N : ℕ} (w : Fin (m + 1) → BarySimplex N) (v : Fin (k + 1) → BarySimplex m)
    (t : BarySimplex k) :
    affSimplexFun w (affSimplexFun v t) = affSimplexFun (fun j => affSimplexFun w (v j)) t := by
  apply Subtype.ext
  funext i
  simp only [affSimplexFun_val, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

lemma affSimplexFun_idVerts_comp {m N : ℕ} (w : Fin (m + 1) → BarySimplex N) :
    affSimplexFun w ∘ idVerts m = w := by
  funext j
  exact affSimplexFun_vertex w j

/-- Ordered vertex chains: formal `ℚ`-combinations of vertex tuples. -/
abbrev VChain (P : Type*) (k : ℕ) := (Fin (k + 1) → P) →₀ ℚ

/-- Boundary of vertex chains: face `i` drops vertex `i`, with sign `(-1)^i`. -/
noncomputable def vboundary (P : Type*) (k : ℕ) : VChain P (k + 1) →ₗ[ℚ] VChain P k :=
  Finsupp.linearCombination ℚ (fun v =>
    ∑ i : Fin (k + 2), Finsupp.single (v ∘ i.succAbove) ((-1 : ℚ) ^ i.val))

lemma vboundary_single {P : Type*} {k : ℕ} (v : Fin (k + 2) → P) (q : ℚ) :
    vboundary P k (Finsupp.single v q) =
      ∑ i : Fin (k + 2), Finsupp.single (v ∘ i.succAbove) (q * (-1 : ℚ) ^ i.val) := by
  rw [vboundary, Finsupp.linearCombination_single, Finset.smul_sum]
  simp only [Finsupp.smul_single, smul_eq_mul]

/-- The involution on face-index pairs that pairs off the terms of the double boundary. -/
def ddSwap (k : ℕ) (p : Fin (k + 3) × Fin (k + 2)) : Fin (k + 3) × Fin (k + 2) :=
  if h : p.2.val < p.1.val then (⟨p.2.val, by omega⟩, ⟨p.1.val - 1, by omega⟩)
  else (⟨p.2.val + 1, by omega⟩, ⟨p.1.val, by omega⟩)

lemma ddSwap_ddSwap (k : ℕ) (p : Fin (k + 3) × Fin (k + 2)) : ddSwap k (ddSwap k p) = p := by
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := p
  by_cases h : j < i
  · have h2 : ¬ (i - 1 < j) := by omega
    simp only [ddSwap, h, h2, dite_true, dite_false, Prod.mk.injEq, Fin.mk.injEq, and_true]
    omega
  · have h2 : i < j + 1 := by omega
    simp only [ddSwap, h, h2, dite_true, dite_false, Prod.mk.injEq, Fin.mk.injEq, true_and]
    omega

lemma ddSwap_ne (k : ℕ) (p : Fin (k + 3) × Fin (k + 2)) : ddSwap k p ≠ p := by
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := p
  unfold ddSwap
  by_cases h : j < i
  · simp only [h, dite_true, ne_eq, Prod.mk.injEq, Fin.mk.injEq]
    omega
  · simp only [h, dite_false, ne_eq, Prod.mk.injEq, Fin.mk.injEq]
    omega

lemma ddSwap_succAbove (k : ℕ) (p : Fin (k + 3) × Fin (k + 2)) (x : Fin (k + 1)) :
    (ddSwap k p).1.succAbove ((ddSwap k p).2.succAbove x) = p.1.succAbove (p.2.succAbove x) := by
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := p
  obtain ⟨x, hx⟩ := x
  unfold ddSwap
  by_cases h : j < i
  · simp only [h, dite_true]
    apply Fin.ext
    simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
    split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] at * <;> omega
  · simp only [h, dite_false]
    apply Fin.ext
    simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
    split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] at * <;> omega

lemma ddSwap_sign (k : ℕ) (p : Fin (k + 3) × Fin (k + 2)) :
    (-1 : ℚ) ^ (ddSwap k p).1.val * (-1 : ℚ) ^ (ddSwap k p).2.val =
      -((-1 : ℚ) ^ p.1.val * (-1 : ℚ) ^ p.2.val) := by
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := p
  unfold ddSwap
  by_cases h : j < i
  · simp only [h, dite_true]
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    simp only [Nat.add_sub_cancel, pow_succ]
    ring
  · simp only [h, dite_false, pow_succ]
    ring

theorem vboundary_vboundary_single {P : Type*} {k : ℕ} (v : Fin (k + 3) → P) :
    vboundary P k (vboundary P (k + 1) (Finsupp.single v 1)) = 0 := by
  rw [vboundary_single, map_sum]
  simp only [vboundary_single]
  rw [← Finset.sum_product']
  refine Finset.sum_involution (fun p _ => ddSwap k p) (fun p _ => ?_)
    (fun p _ _ => ddSwap_ne k p) (fun p _ => Finset.mem_univ _) (fun p _ => ddSwap_ddSwap k p)
  have hf : (v ∘ (ddSwap k p).1.succAbove) ∘ (ddSwap k p).2.succAbove =
      (v ∘ p.1.succAbove) ∘ p.2.succAbove := by
    funext x
    simp only [Function.comp_apply, ddSwap_succAbove]
  rw [hf, ← Finsupp.single_add, one_mul, one_mul, ddSwap_sign, add_neg_cancel,
    Finsupp.single_zero]

theorem vboundary_vboundary {P : Type*} {k : ℕ} (c : VChain P (k + 2)) :
    vboundary P k (vboundary P (k + 1) c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single v q =>
    have : Finsupp.single v q = q • Finsupp.single v (1 : ℚ) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [this, map_smul, map_smul, vboundary_vboundary_single, smul_zero]

/-- Cone with apex `b`: the apex becomes vertex `0`. -/
noncomputable def vcone {P : Type*} {k : ℕ} (b : P) : VChain P k →ₗ[ℚ] VChain P (k + 1) :=
  Finsupp.lmapDomain ℚ ℚ (fun v : Fin (k + 1) → P => (Fin.cons b v : Fin (k + 2) → P))

/-- Augmentation: the sum of the coefficients of a vertex `0`-chain. -/
noncomputable def vaug (P : Type*) : VChain P 0 →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ (fun _ => (1 : ℚ))

lemma vcone_single {P : Type*} {k : ℕ} (b : P) (v : Fin (k + 1) → P) (q : ℚ) :
    vcone b (Finsupp.single v q) = Finsupp.single (Fin.cons b v : Fin (k + 2) → P) q := by
  simp [vcone]

lemma single_eq_smul {α : Type*} (a : α) (q : ℚ) :
    Finsupp.single a q = q • Finsupp.single a (1 : ℚ) := by
  rw [Finsupp.smul_single, smul_eq_mul, mul_one]

theorem vaug_vboundary {P : Type*} (c : VChain P 1) : vaug P (vboundary P 0 c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single v q =>
    rw [vboundary_single, map_sum]
    simp [vaug, Fin.sum_univ_two]

theorem vboundary_vcone_zero {P : Type*} (b : P) (c : VChain P 0) :
    vboundary P 0 (vcone b c) = c - Finsupp.single (fun _ => b) (vaug P c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, map_add, Finsupp.single_add]
    abel
  | single v q =>
    rw [vcone_single, vboundary_single, Fin.sum_univ_two]
    have h0 : (Fin.cons b v : Fin 2 → P) ∘ (0 : Fin 2).succAbove = v := by
      funext x
      simp [Fin.succAbove_zero]
    have h1 : (Fin.cons b v : Fin 2 → P) ∘ (1 : Fin 2).succAbove = fun _ => b := by
      funext x
      have hx : x = 0 := Subsingleton.elim _ _
      subst hx
      rfl
    rw [h0, h1]
    simp [vaug, sub_eq_add_neg, Finsupp.single_neg]

lemma cons_comp_succ_succAbove {P : Type*} {k : ℕ} (b : P) (v : Fin (k + 2) → P) (i : Fin (k + 2)) :
    (Fin.cons b v : Fin (k + 3) → P) ∘ i.succ.succAbove =
      (Fin.cons b (v ∘ i.succAbove) : Fin (k + 2) → P) := by
  funext x
  refine Fin.cases ?_ (fun y => ?_) x
  · simp
  · simp [Fin.succ_succAbove_succ]

theorem vboundary_vcone_succ {P : Type*} {k : ℕ} (b : P) (c : VChain P (k + 1)) :
    vboundary P (k + 1) (vcone b c) = c - vcone b (vboundary P k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, map_add, map_add]
    abel
  | single v q =>
    rw [vcone_single, vboundary_single, Fin.sum_univ_succ, vboundary_single, map_sum]
    have h0 : (Fin.cons b v : Fin (k + 3) → P) ∘ (0 : Fin (k + 3)).succAbove = v := by
      funext x
      simp [Fin.succAbove_zero]
    simp only [h0, Fin.val_zero, pow_zero, mul_one, cons_comp_succ_succAbove, Fin.val_succ, pow_succ,
      vcone_single, sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finsupp.single_neg]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    ring

/-- Push a vertex chain forward along a map of vertex sets. -/
noncomputable def vmap {P Q : Type*} {k : ℕ} (f : P → Q) : VChain P k →ₗ[ℚ] VChain Q k :=
  Finsupp.lmapDomain ℚ ℚ (fun v : Fin (k + 1) → P => f ∘ v)

lemma vmap_single {P Q : Type*} {k : ℕ} (f : P → Q) (v : Fin (k + 1) → P) (q : ℚ) :
    vmap f (Finsupp.single v q) = Finsupp.single (f ∘ v) q := by
  simp [vmap]

theorem vmap_vboundary {P Q : Type*} {k : ℕ} (f : P → Q) (c : VChain P (k + 1)) :
    vmap f (vboundary P k c) = vboundary Q k (vmap f c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | single v q =>
    rw [vboundary_single, map_sum, vmap_single, vboundary_single]
    simp only [vmap_single]
    rfl

theorem vmap_vcone {P Q : Type*} {k : ℕ} (f : P → Q) (b : P) (c : VChain P k) :
    vmap f (vcone b c) = vcone (f b) (vmap f c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | single v q =>
    rw [vcone_single, vmap_single, vmap_single, vcone_single]
    congr 1
    funext x
    refine Fin.cases ?_ (fun y => ?_) x <;> simp

/-- The barycentre of `BarySimplex k`. -/
noncomputable def baryCenter (k : ℕ) : BarySimplex k :=
  ⟨fun _ => 1 / ((k : ℝ) + 1), by
    refine ⟨fun _ => by positivity, ?_⟩
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp⟩

/-- The barycentre of the affine simplex with vertices `v`. -/
noncomputable def simplexBary {k N : ℕ} (v : Fin (k + 1) → BarySimplex N) : BarySimplex N :=
  affSimplexFun v (baryCenter k)

lemma affSimplexFun_simplexBary {k m N : ℕ} (w : Fin (m + 1) → BarySimplex N)
    (v : Fin (k + 1) → BarySimplex m) :
    affSimplexFun w (simplexBary v) = simplexBary (affSimplexFun w ∘ v) := by
  rw [simplexBary, affSimplexFun_comp]
  rfl

/-- Barycentric subdivision of vertex chains: `sdV (k+1) [v] = cone (bary v) (sdV k (∂ [v]))`. -/
noncomputable def sdV (N : ℕ) : (k : ℕ) → VChain (BarySimplex N) k →ₗ[ℚ] VChain (BarySimplex N) k
  | 0 => LinearMap.id
  | k + 1 => Finsupp.linearCombination ℚ (fun v =>
      vcone (simplexBary v) (sdV N k (vboundary (BarySimplex N) k (Finsupp.single v 1))))

lemma sdV_zero (N : ℕ) (c : VChain (BarySimplex N) 0) : sdV N 0 c = c := rfl

lemma sdV_succ_single (N k : ℕ) (v : Fin (k + 2) → BarySimplex N) :
    sdV N (k + 1) (Finsupp.single v 1) =
      vcone (simplexBary v) (sdV N k (vboundary (BarySimplex N) k (Finsupp.single v 1))) := by
  rw [sdV, Finsupp.linearCombination_single, one_smul]

/-- Subdivision commutes with the boundary on vertex chains. -/
theorem vboundary_sdV (N : ℕ) : ∀ (k : ℕ) (c : VChain (BarySimplex N) (k + 1)),
    vboundary _ k (sdV N (k + 1) c) = sdV N k (vboundary _ k c)
  | 0, c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    | single v q =>
      rw [single_eq_smul, map_smul, map_smul, map_smul, map_smul, sdV_succ_single, sdV_zero,
        vboundary_vcone_zero, vaug_vboundary, Finsupp.single_zero, sub_zero]
  | k + 1, c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    | single v q =>
      rw [single_eq_smul, map_smul, map_smul, map_smul, map_smul, sdV_succ_single,
        vboundary_vcone_succ, vboundary_sdV N k, vboundary_vboundary, map_zero, map_zero, sub_zero]

/-- Subdivision is natural for affine maps of simplices. -/
theorem vmap_sdV {m N : ℕ} (w : Fin (m + 1) → BarySimplex N) : ∀ (k : ℕ) (c : VChain (BarySimplex m) k),
    vmap (affSimplexFun w) (sdV m k c) = sdV N k (vmap (affSimplexFun w) c)
  | 0, c => rfl
  | k + 1, c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    | single v q =>
      rw [single_eq_smul, map_smul, map_smul, map_smul, map_smul, sdV_succ_single, vmap_vcone,
        vmap_sdV w k, vmap_vboundary, vmap_single, sdV_succ_single, affSimplexFun_simplexBary]

/-- Realise a vertex chain in `BarySimplex N` as a singular chain through `s`. -/
noncomputable def sdRealize {N k : ℕ} {E : Type*} [TopologicalSpace E] (s : Simplex N E) :
    VChain (BarySimplex N) k →ₗ[ℚ] Chain k E :=
  Finsupp.lmapDomain ℚ ℚ (fun v : Fin (k + 1) → BarySimplex N => s.comp (affSimplex v))

lemma sdRealize_single {N k : ℕ} {E : Type*} [TopologicalSpace E] (s : Simplex N E)
    (v : Fin (k + 1) → BarySimplex N) (q : ℚ) :
    sdRealize s (Finsupp.single v q) = Finsupp.single (s.comp (affSimplex v)) q := by
  simp [sdRealize]

/-- Barycentric subdivision of singular chains: `sd s = s_# (sdV [e_0, ..., e_k])`. -/
noncomputable def sdChain (k : ℕ) (E : Type*) [TopologicalSpace E] : Chain k E →ₗ[ℚ] Chain k E :=
  Finsupp.linearCombination ℚ (fun s : Simplex k E =>
    sdRealize s (sdV k k (Finsupp.single (idVerts k) 1)))

lemma sdChain_single {k : ℕ} {E : Type*} [TopologicalSpace E] (s : Simplex k E) (q : ℚ) :
    sdChain k E (Finsupp.single s q) = q • sdRealize s (sdV k k (Finsupp.single (idVerts k) 1)) := by
  rw [sdChain, Finsupp.linearCombination_single]

lemma boundary_single_eq {k : ℕ} {E : Type*} [TopologicalSpace E] (s : Simplex (k + 1) E) (q : ℚ) :
    boundary k (Finsupp.single s q) =
      ∑ i : Fin (k + 2), Finsupp.single (simplexFace s i) (q * (-1 : ℚ) ^ i.val) := by
  rw [boundary, Finsupp.linearCombination_single, Finset.smul_sum]
  simp only [Finsupp.smul_single, smul_eq_mul]

lemma simplexFace_comp_affSimplex {N k : ℕ} {E : Type*} [TopologicalSpace E] (s : Simplex N E)
    (v : Fin (k + 2) → BarySimplex N) (i : Fin (k + 2)) :
    simplexFace (s.comp (affSimplex v)) i = s.comp (affSimplex (v ∘ i.succAbove)) := by
  ext t
  simp only [simplexFace, ContinuousMap.comp_apply, ContinuousMap.coe_mk, affSimplex_apply,
    affSimplexFun_map]

lemma simplexFace_eq_comp {k : ℕ} {E : Type*} [TopologicalSpace E] (s : Simplex (k + 1) E)
    (i : Fin (k + 2)) : simplexFace s i = s.comp (affSimplex (idVerts (k + 1) ∘ i.succAbove)) := by
  ext t
  simp only [simplexFace, ContinuousMap.comp_apply, ContinuousMap.coe_mk, affSimplex_apply,
    ← affSimplexFun_map, affSimplexFun_idVerts]

lemma comp_affSimplex_comp {k m N : ℕ} {E : Type*} [TopologicalSpace E] (s : Simplex N E)
    (w : Fin (m + 1) → BarySimplex N) (v : Fin (k + 1) → BarySimplex m) :
    (s.comp (affSimplex w)).comp (affSimplex v) = s.comp (affSimplex (affSimplexFun w ∘ v)) := by
  ext t
  simp only [ContinuousMap.comp_apply, affSimplex_apply, affSimplexFun_comp]
  rfl

theorem boundary_sdRealize {N k : ℕ} {E : Type*} [TopologicalSpace E] (s : Simplex N E)
    (c : VChain (BarySimplex N) (k + 1)) :
    boundary k (sdRealize s c) = sdRealize s (vboundary _ k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | single v q =>
    rw [sdRealize_single, boundary_single_eq, vboundary_single, map_sum]
    simp only [sdRealize_single, simplexFace_comp_affSimplex]

theorem sdRealize_comp {k m N : ℕ} {E : Type*} [TopologicalSpace E] (s : Simplex N E)
    (w : Fin (m + 1) → BarySimplex N) (c : VChain (BarySimplex m) k) :
    sdRealize (s.comp (affSimplex w)) c = sdRealize s (vmap (affSimplexFun w) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | single v q =>
    rw [sdRealize_single, vmap_single, sdRealize_single, comp_affSimplex_comp]

/-- Barycentric subdivision is a chain map: `∂ ∘ sd = sd ∘ ∂`. -/
theorem boundary_sdChain {k : ℕ} {E : Type*} [TopologicalSpace E] (c : Chain (k + 1) E) :
    boundary k (sdChain (k + 1) E c) = sdChain k E (boundary k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | single s q =>
    rw [sdChain_single, map_smul, boundary_sdRealize, vboundary_sdV, boundary_single_eq, map_sum,
      vboundary_single, map_sum, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sdChain_single, simplexFace_eq_comp, sdRealize_comp, vmap_sdV, vmap_single,
      affSimplexFun_idVerts_comp, single_eq_smul, map_smul, map_smul, smul_smul]
    ring_nf

/-- A chain lies in `supported p` iff every simplex with nonzero coefficient satisfies `p`. -/
lemma chain_mem_supported_iff {α : Type*} (p : Set α) (c : α →₀ ℚ) :
    c ∈ Finsupp.supported ℚ ℚ p ↔ ∀ s, c s ≠ 0 → s ∈ p := by
  rw [Finsupp.mem_supported]
  constructor
  · intro h s hs
    exact h (Finsupp.mem_support_iff.2 hs)
  · intro h s hs
    exact h s (Finsupp.mem_support_iff.1 hs)

lemma mapDomain_mem_supported {α β : Type*} {p : Set β} (g : α → β) (hg : ∀ a, g a ∈ p)
    (c : α →₀ ℚ) : Finsupp.mapDomain g c ∈ Finsupp.supported ℚ ℚ p := by
  classical
  rw [Finsupp.mem_supported]
  intro b hb
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hb)
  exact hg a

lemma linearCombination_mem_supported {α β : Type*} {p : Set α} {q : Set β}
    (f : α → (β →₀ ℚ)) (hf : ∀ a ∈ p, f a ∈ Finsupp.supported ℚ ℚ q) {c : α →₀ ℚ}
    (hc : c ∈ Finsupp.supported ℚ ℚ p) :
    Finsupp.linearCombination ℚ f c ∈ Finsupp.supported ℚ ℚ q := by
  rw [Finsupp.linearCombination_apply]
  refine Submodule.finsuppSum_mem _ _ _ _ fun a ha => Submodule.smul_mem _ _ (hf a ?_)
  exact (Finsupp.mem_supported ℚ c).1 hc (Finsupp.mem_support_iff.2 ha)

lemma sdChain_mem_supported {k : ℕ} {E : Type*} [TopologicalSpace E] {p : Set (Simplex k E)}
    (hp : ∀ s ∈ p, ∀ v : Fin (k + 1) → BarySimplex k, s.comp (affSimplex v) ∈ p)
    {c : Chain k E} (hc : c ∈ Finsupp.supported ℚ ℚ p) :
    sdChain k E c ∈ Finsupp.supported ℚ ℚ p :=
  linearCombination_mem_supported _ (fun s hs => mapDomain_mem_supported _ (hp s hs) _) hc

/-- `sd` keeps chains inside `X`. -/
theorem chainIn_sdChain {k : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E} {c : Chain k E}
    (hc : ChainIn X c) : ChainIn X (sdChain k E c) := by
  have h := sdChain_mem_supported (p := {s : Simplex k E | ∀ t, s t ∈ X})
    (fun s hs v t => hs (affSimplex v t)) ((chain_mem_supported_iff _ c).2 hc)
  exact (chain_mem_supported_iff _ _).1 h

/-- Affine-coordinate form of `affSimplexFun v`, in the parameters omitting vertex `0`. -/
def affParam {k N : ℕ} (v : Fin (k + 1) → BarySimplex N) (u : Param k) : Param N :=
  fun i => (1 - ∑ j, u j) * (v 0).val i.succ + ∑ j, u j * (v j.succ).val i.succ

lemma contDiff_affParam {k N : ℕ} (v : Fin (k + 1) → BarySimplex N) (r : ℕ) :
    ContDiff ℝ r (affParam v) := by
  rw [contDiff_pi]
  intro i
  refine ((contDiff_const.sub (ContDiff.sum fun j _ => contDiff_apply ℝ ℝ j)).mul
    contDiff_const).add (ContDiff.sum fun j _ => (contDiff_apply ℝ ℝ j).mul contDiff_const)

lemma affParam_bary {k N : ℕ} (v : Fin (k + 1) → BarySimplex N) (t : BarySimplex k) :
    affParam v (fun j => t.val j.succ) = fun i => (affSimplexFun v t).val i.succ := by
  funext i
  have ht := t.property.2
  rw [Fin.sum_univ_succ] at ht
  rw [affParam, affSimplexFun_val, Fin.sum_univ_succ]
  congr 1
  congr 1
  linarith

theorem isSmoothSimplex_comp_affSimplex {k N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s : Simplex N E} (hs : IsSmoothSimplex s) (v : Fin (k + 1) → BarySimplex N) :
    IsSmoothSimplex (s.comp (affSimplex v)) := by
  obtain ⟨g, hg, hgs⟩ := hs
  refine ⟨fun u => g (affParam v u), fun r => (hg r).comp (contDiff_affParam v r), fun t => ?_⟩
  show g (affParam v (fun j => t.val j.succ)) = s (affSimplexFun v t)
  rw [affParam_bary]
  exact hgs _

/-- `sd` keeps chains smooth. -/
theorem isSmoothChain_sdChain {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : Chain k E} (hc : IsSmoothChain c) : IsSmoothChain (sdChain k E c) := by
  have h := sdChain_mem_supported (p := {s : Simplex k E | IsSmoothSimplex s})
    (fun s hs v => isSmoothSimplex_comp_affSimplex hs v) ((chain_mem_supported_iff _ c).2 hc)
  exact (chain_mem_supported_iff _ _).1 h

/-! ### Mesh of iterated subdivision -/

/-- All vertices of `v` are pairwise within distance `δ` (sup metric on barycentric coordinates). -/
def VertsWithin {k N : ℕ} (v : Fin (k + 1) → BarySimplex N) (δ : ℝ) : Prop :=
  ∀ i j, dist (v i) (v j) ≤ δ

lemma affSimplexFun_val_eq_sum {k N : ℕ} (v : Fin (k + 1) → BarySimplex N) (t : BarySimplex k) :
    (affSimplexFun v t).val = ∑ j, t.val j • (v j).val := by
  funext i
  simp [affSimplexFun_val, Finset.sum_apply, smul_eq_mul]

lemma dist_bary_le_one {N : ℕ} (x y : BarySimplex N) : dist x y ≤ 1 := by
  rw [Subtype.dist_eq, dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  have hx : x.val i ≤ 1 := by
    rw [← x.property.2]
    exact Finset.single_le_sum (fun j _ => x.property.1 j) (Finset.mem_univ i)
  have hy : y.val i ≤ 1 := by
    rw [← y.property.2]
    exact Finset.single_le_sum (fun j _ => y.property.1 j) (Finset.mem_univ i)
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [x.property.1 i, y.property.1 i]

/-- Two points of an affine simplex whose vertices are pairwise `δ`-close. -/
theorem dist_affSimplexFun_le {k N : ℕ} {v : Fin (k + 1) → BarySimplex N} {δ : ℝ}
    (hv : VertsWithin v δ) (t t' : BarySimplex k) :
    dist (affSimplexFun v t) (affSimplexFun v t') ≤ (1 - ∑ i, t.val i * t'.val i) * δ := by
  have ht := t.property.2
  have ht' := t'.property.2
  rw [Subtype.dist_eq, dist_eq_norm, affSimplexFun_val_eq_sum, affSimplexFun_val_eq_sum]
  have key : ∑ i, t.val i • (v i).val - ∑ j, t'.val j • (v j).val =
      ∑ i, ∑ j, (t.val i * t'.val j) • ((v i).val - (v j).val) := by
    simp only [smul_sub, Finset.sum_sub_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_smul, ← Finset.mul_sum, ht', mul_one]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_smul, ← Finset.sum_mul, ht, one_mul]
  rw [key]
  have hterm : ∀ i j, ‖(t.val i * t'.val j) • ((v i).val - (v j).val)‖ ≤
      t.val i * t'.val j * δ - (if i = j then t.val i * t'.val j * δ else 0) := by
    intro i j
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (t.property.1 i) (t'.property.1 j))]
    split_ifs with hij
    · subst hij
      simp
    · rw [sub_zero]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (t.property.1 i) (t'.property.1 j))
      have := hv i j
      rwa [Subtype.dist_eq, dist_eq_norm] at this
  calc ‖∑ i, ∑ j, (t.val i * t'.val j) • ((v i).val - (v j).val)‖
      ≤ ∑ i, ∑ j, ‖(t.val i * t'.val j) • ((v i).val - (v j).val)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
    _ ≤ ∑ i, ∑ j, (t.val i * t'.val j * δ - (if i = j then t.val i * t'.val j * δ else 0)) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
    _ = (1 - ∑ i, t.val i * t'.val i) * δ := by
        simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
        have h1 : ∑ i, ∑ j, t.val i * t'.val j * δ = δ := by
          simp only [← Finset.sum_mul, ← Finset.mul_sum, ht', mul_one, ht, one_mul]
        rw [h1, ← Finset.sum_mul]
        ring

lemma dist_simplexBary_le {k N : ℕ} {v : Fin (k + 1) → BarySimplex N} {δ : ℝ}
    (hv : VertsWithin v δ) (t : BarySimplex k) :
    dist (simplexBary v) (affSimplexFun v t) ≤ (k : ℝ) / ((k : ℝ) + 1) * δ := by
  refine (dist_affSimplexFun_le hv (baryCenter k) t).trans (le_of_eq ?_)
  have ht := t.property.2
  have h : ∑ i, (baryCenter k).val i * t.val i = 1 / ((k : ℝ) + 1) := by
    simp only [baryCenter, ← Finset.mul_sum, ht, mul_one]
  rw [h]
  field_simp
  ring

lemma linearMap_mem_supported {α β : Type*} {p : Set α} {q : Set β}
    (L : (α →₀ ℚ) →ₗ[ℚ] (β →₀ ℚ)) (hL : ∀ a ∈ p, L (Finsupp.single a 1) ∈ Finsupp.supported ℚ ℚ q)
    {c : α →₀ ℚ} (hc : c ∈ Finsupp.supported ℚ ℚ p) : L c ∈ Finsupp.supported ℚ ℚ q := by
  rw [← Finsupp.sum_single c, map_finsuppSum]
  refine Submodule.finsuppSum_mem _ _ _ _ fun a ha => ?_
  rw [single_eq_smul, map_smul]
  exact Submodule.smul_mem _ _ (hL a ((Finsupp.mem_supported ℚ c).1 hc (Finsupp.mem_support_iff.2 ha)))

lemma vcone_mem_supported {P : Type*} {k : ℕ} (b : P) {p : Set (Fin (k + 1) → P)}
    {c : VChain P k} (hc : c ∈ Finsupp.supported ℚ ℚ p) :
    vcone b c ∈ Finsupp.supported ℚ ℚ
      ((fun v : Fin (k + 1) → P => (Fin.cons b v : Fin (k + 2) → P)) '' p) := by
  rw [← Finsupp.lmapDomain_supported]
  exact Submodule.mem_map_of_mem hc

/-- One subdivision shrinks vertex distances by the factor `k/(k+1)`, inside the original simplex. -/
theorem sdV_single_mem_supported (N : ℕ) : ∀ (k : ℕ) (v : Fin (k + 1) → BarySimplex N) (δ : ℝ),
    0 ≤ δ → VertsWithin v δ →
    sdV N k (Finsupp.single v 1) ∈ Finsupp.supported ℚ ℚ
      {w | VertsWithin w ((k : ℝ) / ((k : ℝ) + 1) * δ) ∧ ∀ j, ∃ t, w j = affSimplexFun v t}
  | 0, v, δ, hδ, hv => by
    rw [sdV_zero]
    refine Finsupp.single_mem_supported ℚ _ ⟨fun i j => ?_, fun j => ⟨_, (affSimplexFun_vertex v j).symm⟩⟩
    rw [show i = j from Fin.ext (by have := i.2; have := j.2; omega), dist_self]
    simp
  | k + 1, v, δ, hδ, hv => by
    rw [sdV_succ_single]
    have hface : sdV N k (vboundary _ k (Finsupp.single v 1)) ∈ Finsupp.supported ℚ ℚ
        {w : Fin (k + 1) → BarySimplex N | VertsWithin w ((k : ℝ) / ((k : ℝ) + 1) * δ) ∧
          ∀ j, ∃ t, w j = affSimplexFun v t} := by
      rw [vboundary_single, map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [single_eq_smul, map_smul]
      refine Submodule.smul_mem _ _ (Finsupp.supported_mono ?_
        (sdV_single_mem_supported N k (v ∘ i.succAbove) δ hδ (fun a b => hv _ _)))
      rintro w ⟨hw1, hw2⟩
      refine ⟨hw1, fun j => ?_⟩
      obtain ⟨t, ht⟩ := hw2 j
      exact ⟨_, ht.trans (affSimplexFun_map v i.succAbove t).symm⟩
    refine Finsupp.supported_mono ?_ (vcone_mem_supported (simplexBary v) hface)
    rintro _ ⟨w, ⟨hw1, hw2⟩, rfl⟩
    have hk : (k : ℝ) / ((k : ℝ) + 1) * δ ≤ ((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) * δ := by
      refine mul_le_mul_of_nonneg_right ?_ hδ
      push_cast
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hk0 : 0 ≤ ((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) * δ := by positivity
    have hb : ∀ j, dist (simplexBary v) (w j) ≤ ((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) * δ := by
      intro j
      obtain ⟨t, ht⟩ := hw2 j
      rw [ht]
      exact dist_simplexBary_le hv t
    refine ⟨fun i j => ?_, fun j => ?_⟩
    · refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · simpa using hk0
      · simpa using hb j'
      · simpa [dist_comm] using hb i'
      · simpa using (hw1 i' j').trans hk
    · refine Fin.cases ?_ (fun j' => ?_) j
      · exact ⟨baryCenter (k + 1), rfl⟩
      · simpa using hw2 j'

theorem sdChain_sdRealize {k : ℕ} {E : Type*} [TopologicalSpace E] (s : Simplex k E)
    (c : VChain (BarySimplex k) k) : sdChain k E (sdRealize s c) = sdRealize s (sdV k k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | single v q =>
    rw [single_eq_smul v q, map_smul, map_smul, map_smul, map_smul, sdRealize_single, sdChain_single,
      one_smul, sdRealize_comp, vmap_sdV, vmap_single, affSimplexFun_idVerts_comp]

lemma comp_affSimplex_idVerts {k : ℕ} {E : Type*} [TopologicalSpace E] (s : Simplex k E) :
    s.comp (affSimplex (idVerts k)) = s := by
  ext t
  simp only [ContinuousMap.comp_apply, affSimplex_apply, affSimplexFun_idVerts]

theorem sdChain_iterate_single {k : ℕ} {E : Type*} [TopologicalSpace E] (s : Simplex k E) (n : ℕ) :
    (sdChain k E)^[n] (Finsupp.single s 1) =
      sdRealize s ((sdV k k)^[n] (Finsupp.single (idVerts k) 1)) := by
  induction n with
  | zero => simp [sdRealize_single, comp_affSimplex_idVerts]
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, sdChain_sdRealize]

lemma sdV_iterate_mem_supported (k n : ℕ) :
    (sdV k k)^[n] (Finsupp.single (idVerts k) 1) ∈ Finsupp.supported ℚ ℚ
      {w | VertsWithin w (((k : ℝ) / ((k : ℝ) + 1)) ^ n)} := by
  induction n with
  | zero =>
    refine Finsupp.single_mem_supported ℚ _ fun i j => ?_
    simpa using dist_bary_le_one (idVerts k i) (idVerts k j)
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine linearMap_mem_supported _ (fun w hw => Finsupp.supported_mono ?_
      (sdV_single_mem_supported k k w _ (by positivity) hw)) ih
    rintro u ⟨hu, -⟩
    show VertsWithin u _
    rw [pow_succ, mul_comm]
    exact hu

/-- Mesh of iterated subdivision: every simplex of `sd^[n] s` is `s` precomposed with an affine
simplex of diameter at most `(k/(k+1))^n` (sup metric on barycentric coordinates). -/
theorem sdChain_iterate_mesh {k : ℕ} {E : Type*} [TopologicalSpace E] (s : Simplex k E) (n : ℕ)
    (s' : Simplex k E) (hs' : (sdChain k E)^[n] (Finsupp.single s 1) s' ≠ 0) :
    ∃ w : Fin (k + 1) → BarySimplex k, s' = s.comp (affSimplex w) ∧
      ∀ t t', dist (affSimplex w t) (affSimplex w t') ≤ ((k : ℝ) / ((k : ℝ) + 1)) ^ n := by
  have hmem : (sdChain k E)^[n] (Finsupp.single s 1) ∈ Finsupp.supported ℚ ℚ
      ((fun v : Fin (k + 1) → BarySimplex k => s.comp (affSimplex v)) ''
        {w | VertsWithin w (((k : ℝ) / ((k : ℝ) + 1)) ^ n)}) := by
    rw [sdChain_iterate_single, sdRealize, ← Finsupp.lmapDomain_supported]
    exact Submodule.mem_map_of_mem (sdV_iterate_mem_supported k n)
  obtain ⟨w, hw, rfl⟩ := (chain_mem_supported_iff _ _).1 hmem s' hs'
  refine ⟨w, rfl, fun t t' => ?_⟩
  have hδ : 0 ≤ ((k : ℝ) / ((k : ℝ) + 1)) ^ n := by positivity
  refine (dist_affSimplexFun_le hw t t').trans ?_
  have hsum : 0 ≤ ∑ i, t.val i * t'.val i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (t.property.1 i) (t'.property.1 i)
  nlinarith

theorem tendsto_sd_mesh (k : ℕ) :
    Filter.Tendsto (fun n : ℕ => ((k : ℝ) / ((k : ℝ) + 1)) ^ n) Filter.atTop (nhds 0) := by
  refine tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ?_
  rw [div_lt_one (by positivity)]
  linarith

end Subdivision


/-! ## Subdivision chain homotopy and iterated smallness

Conventions match `Subdivision`:
`sdHomV N 0 = 0`,
`sdHomV N (k+1) [v] = vcone (simplexBary v) (sdV N (k+1) [v] - [v] - sdHomV N k (vboundary _ k [v]))`,
`sdHomChain k E s = sdRealize s (sdHomV k k [idVerts k])`,
`sdHomIter k E 0 = 0`,
`sdHomIter k E (N+1) = sdHomIter k E N + (sdHomChain k E).comp ((sdChain k E) ^ N)`.
Main results: `vboundary_sdHomV_zero`, `vboundary_sdHomV_succ`, `vmap_sdHomV`,
`boundary_sdHomChain_zero`, `boundary_sdHomChain`, `isSmoothChain_sdHomChain`, `chainIn_sdHomChain`,
`boundary_sdChain_iterate`, `boundary_sdHomIter_zero`, `boundary_sdHomIter`,
`isSmoothChain_sdHomIter`, `isSmoothChain_sdChain_iterate`, `chainIn_sdHomIter`,
`chainIn_sdChain_iterate`, `exists_sdChain_iterate_small`. -/

section SubdivisionHomotopy

/-- Chain homotopy on vertex chains between `id` and `sdV`:
`sdHomV N 0 = 0`, and `sdHomV N (k+1) [v] = cone (bary v) (sdV [v] - [v] - sdHomV (∂ [v]))`. -/
noncomputable def sdHomV (N : ℕ) :
    (k : ℕ) → VChain (BarySimplex N) k →ₗ[ℚ] VChain (BarySimplex N) (k + 1)
  | 0 => 0
  | k + 1 => Finsupp.linearCombination ℚ fun v =>
      vcone (simplexBary v) (sdV N (k + 1) (Finsupp.single v 1) - Finsupp.single v 1 -
        sdHomV N k (vboundary (BarySimplex N) k (Finsupp.single v 1)))

lemma sdh_sdHomV_zero (N : ℕ) (c : VChain (BarySimplex N) 0) : sdHomV N 0 c = 0 := rfl

lemma sdh_sdHomV_succ_single (N k : ℕ) (v : Fin (k + 2) → BarySimplex N) :
    sdHomV N (k + 1) (Finsupp.single v 1) =
      vcone (simplexBary v) (sdV N (k + 1) (Finsupp.single v 1) - Finsupp.single v 1 -
        sdHomV N k (vboundary (BarySimplex N) k (Finsupp.single v 1))) := by
  rw [sdHomV, Finsupp.linearCombination_single, one_smul]

theorem vboundary_sdHomV_zero (N : ℕ) (c : VChain (BarySimplex N) 0) :
    vboundary (BarySimplex N) 0 (sdHomV N 0 c) = sdV N 0 c - c := by
  rw [sdh_sdHomV_zero, sdV_zero, map_zero, sub_self]

theorem vboundary_sdHomV_succ (N : ℕ) : ∀ (k : ℕ) (c : VChain (BarySimplex N) (k + 1)),
    vboundary (BarySimplex N) (k + 1) (sdHomV N (k + 1) c) +
      sdHomV N k (vboundary (BarySimplex N) k c) = sdV N (k + 1) c - c
  | 0, c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy =>
      rw [map_add, map_add, map_add, map_add, map_add]
      have h := congr_arg₂ (· + ·) hx hy
      calc vboundary (BarySimplex N) 1 (sdHomV N 1 x) +
              vboundary (BarySimplex N) 1 (sdHomV N 1 y) +
              (sdHomV N 0 (vboundary (BarySimplex N) 0 x) +
                sdHomV N 0 (vboundary (BarySimplex N) 0 y))
          = (vboundary (BarySimplex N) 1 (sdHomV N 1 x) +
              sdHomV N 0 (vboundary (BarySimplex N) 0 x)) +
            (vboundary (BarySimplex N) 1 (sdHomV N 1 y) +
              sdHomV N 0 (vboundary (BarySimplex N) 0 y)) := by abel
        _ = (sdV N 1 x - x) + (sdV N 1 y - y) := h
        _ = sdV N 1 x + sdV N 1 y - (x + y) := by abel
    | single v q =>
      rw [single_eq_smul, map_smul, map_smul, map_smul, map_smul, map_smul,
        ← smul_add, ← smul_sub]
      congr 1
      rw [sdh_sdHomV_succ_single, sdh_sdHomV_zero, add_zero, vboundary_vcone_succ]
      have hb : vboundary (BarySimplex N) 0
          (sdV N 1 (Finsupp.single v 1) - Finsupp.single v 1 - 0) = 0 := by
        rw [sub_zero, map_sub, vboundary_sdV N 0, sdV_zero, sub_self]
      rw [hb, map_zero, sub_zero, sub_zero]
  | k + 1, c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy =>
      rw [map_add, map_add, map_add, map_add, map_add]
      have h := congr_arg₂ (· + ·) hx hy
      calc vboundary (BarySimplex N) (k + 2) (sdHomV N (k + 2) x) +
              vboundary (BarySimplex N) (k + 2) (sdHomV N (k + 2) y) +
              (sdHomV N (k + 1) (vboundary (BarySimplex N) (k + 1) x) +
                sdHomV N (k + 1) (vboundary (BarySimplex N) (k + 1) y))
          = (vboundary (BarySimplex N) (k + 2) (sdHomV N (k + 2) x) +
              sdHomV N (k + 1) (vboundary (BarySimplex N) (k + 1) x)) +
            (vboundary (BarySimplex N) (k + 2) (sdHomV N (k + 2) y) +
              sdHomV N (k + 1) (vboundary (BarySimplex N) (k + 1) y)) := by abel
        _ = (sdV N (k + 2) x - x) + (sdV N (k + 2) y - y) := h
        _ = sdV N (k + 2) x + sdV N (k + 2) y - (x + y) := by abel
    | single v q =>
      rw [single_eq_smul, map_smul, map_smul, map_smul, map_smul, map_smul,
        ← smul_add, ← smul_sub]
      congr 1
      rw [sdh_sdHomV_succ_single, vboundary_vcone_succ]
      have ih := vboundary_sdHomV_succ N k (vboundary (BarySimplex N) (k + 1) (Finsupp.single v 1))
      rw [vboundary_vboundary, map_zero, add_zero] at ih
      have hb : vboundary (BarySimplex N) (k + 1)
          (sdV N (k + 2) (Finsupp.single v 1) - Finsupp.single v 1 -
            sdHomV N (k + 1) (vboundary (BarySimplex N) (k + 1) (Finsupp.single v 1))) = 0 := by
        rw [map_sub, map_sub, vboundary_sdV N (k + 1), ih]
        abel
      rw [hb, map_zero, sub_zero]
      abel

theorem vmap_sdHomV {m N : ℕ} (w : Fin (m + 1) → BarySimplex N) :
    ∀ (k : ℕ) (c : VChain (BarySimplex m) k),
      vmap (affSimplexFun w) (sdHomV m k c) = sdHomV N k (vmap (affSimplexFun w) c)
  | 0, c => by simp [sdh_sdHomV_zero]
  | k + 1, c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    | single v q =>
      rw [single_eq_smul, map_smul, map_smul, map_smul, map_smul, sdh_sdHomV_succ_single,
        vmap_vcone, vmap_single, sdh_sdHomV_succ_single, affSimplexFun_simplexBary]
      congr 2
      rw [map_sub, map_sub, vmap_sdV w (k + 1), vmap_single, vmap_sdHomV w k,
        vmap_vboundary, vmap_single]

/-- Singular-chain subdivision homotopy `sdHomChain : Chain k E → Chain (k+1) E`. -/
noncomputable def sdHomChain (k : ℕ) (E : Type*) [TopologicalSpace E] :
    Chain k E →ₗ[ℚ] Chain (k + 1) E :=
  Finsupp.linearCombination ℚ fun s =>
    sdRealize s (sdHomV k k (Finsupp.single (idVerts k) 1))

lemma sdh_sdHomChain_single {k : ℕ} {E : Type*} [TopologicalSpace E] (s : Simplex k E) (q : ℚ) :
    sdHomChain k E (Finsupp.single s q) =
      q • sdRealize s (sdHomV k k (Finsupp.single (idVerts k) 1)) := by
  rw [sdHomChain, Finsupp.linearCombination_single]

theorem boundary_sdHomChain_zero {E : Type*} [TopologicalSpace E] (c : Chain 0 E) :
    boundary 0 (sdHomChain 0 E c) = sdChain 0 E c - c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, map_add, map_add]
    calc boundary 0 (sdHomChain 0 E x) + boundary 0 (sdHomChain 0 E y)
        = (sdChain 0 E x - x) + (sdChain 0 E y - y) := by rw [hx, hy]
      _ = sdChain 0 E x + sdChain 0 E y - (x + y) := by abel
  | single s q =>
    rw [sdh_sdHomChain_single, sdh_sdHomV_zero, map_zero, smul_zero, map_zero,
      sdChain_single, sdV_zero, sdRealize_single, comp_affSimplex_idVerts,
      ← single_eq_smul, sub_self]

theorem boundary_sdHomChain {k : ℕ} {E : Type*} [TopologicalSpace E] (c : Chain (k + 1) E) :
    boundary (k + 1) (sdHomChain (k + 1) E c) + sdHomChain k E (boundary k c) =
      sdChain (k + 1) E c - c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, map_add, map_add, map_add, map_add]
    calc boundary (k + 1) (sdHomChain (k + 1) E x) +
            boundary (k + 1) (sdHomChain (k + 1) E y) +
            (sdHomChain k E (boundary k x) + sdHomChain k E (boundary k y))
        = (boundary (k + 1) (sdHomChain (k + 1) E x) + sdHomChain k E (boundary k x)) +
          (boundary (k + 1) (sdHomChain (k + 1) E y) + sdHomChain k E (boundary k y)) := by abel
      _ = (sdChain (k + 1) E x - x) + (sdChain (k + 1) E y - y) := by rw [hx, hy]
      _ = sdChain (k + 1) E x + sdChain (k + 1) E y - (x + y) := by abel
  | single s q =>
    rw [single_eq_smul, map_smul, map_smul, map_smul, map_smul, map_smul, ← smul_add, ← smul_sub]
    congr 1
    rw [sdh_sdHomChain_single, one_smul, boundary_sdRealize]
    have h2 : sdHomChain k E (boundary k (Finsupp.single s 1)) =
        sdRealize s (sdHomV (k + 1) k (vboundary (BarySimplex (k + 1)) k
          (Finsupp.single (idVerts (k + 1)) 1))) := by
      rw [boundary_single_eq, map_sum, vboundary_single, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [sdh_sdHomChain_single, simplexFace_eq_comp, sdRealize_comp, vmap_sdHomV, vmap_single,
        affSimplexFun_idVerts_comp, ← map_smul, ← map_smul, Finsupp.smul_single,
        smul_eq_mul, mul_one]
    rw [h2, ← map_add, vboundary_sdHomV_succ, map_sub, sdRealize_single, comp_affSimplex_idVerts,
      sdChain_single, one_smul]

lemma sdh_sdHomChain_mem_supported {k : ℕ} {E : Type*} [TopologicalSpace E]
    {p : Set (Simplex (k + 1) E)} {q : Set (Simplex k E)}
    (hp : ∀ s ∈ q, ∀ v : Fin (k + 2) → BarySimplex k, s.comp (affSimplex v) ∈ p)
    {c : Chain k E} (hc : c ∈ Finsupp.supported ℚ ℚ q) :
    sdHomChain k E c ∈ Finsupp.supported ℚ ℚ p :=
  linearCombination_mem_supported _ (fun s hs => mapDomain_mem_supported _ (hp s hs) _) hc

/-- `sdHomChain` keeps chains smooth. -/
theorem isSmoothChain_sdHomChain {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : Chain k E} (hc : IsSmoothChain c) : IsSmoothChain (sdHomChain k E c) := by
  have h := sdh_sdHomChain_mem_supported (p := {s : Simplex (k + 1) E | IsSmoothSimplex s})
    (q := {s : Simplex k E | IsSmoothSimplex s})
    (fun s hs v => isSmoothSimplex_comp_affSimplex hs v) ((chain_mem_supported_iff _ c).2 hc)
  exact (chain_mem_supported_iff _ _).1 h

/-- `sdHomChain` keeps chains inside `X`. -/
theorem chainIn_sdHomChain {k : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E} {c : Chain k E}
    (hc : ChainIn X c) : ChainIn X (sdHomChain k E c) := by
  have h := sdh_sdHomChain_mem_supported (p := {s : Simplex (k + 1) E | ∀ t, s t ∈ X})
    (q := {s : Simplex k E | ∀ t, s t ∈ X})
    (fun s hs v t => hs (affSimplex v t)) ((chain_mem_supported_iff _ c).2 hc)
  exact (chain_mem_supported_iff _ _).1 h

/-- Iterated subdivision chain homotopy from `id` to `sdChain^[N]`. -/
noncomputable def sdHomIter (k : ℕ) (E : Type*) [TopologicalSpace E] :
    ℕ → Chain k E →ₗ[ℚ] Chain (k + 1) E
  | 0 => 0
  | N + 1 => sdHomIter k E N + (sdHomChain k E).comp ((sdChain k E) ^ N)

lemma sdh_sdChain_pow_apply {k : ℕ} {E : Type*} [TopologicalSpace E] (N : ℕ) (c : Chain k E) :
    ((sdChain k E) ^ N) c = (sdChain k E)^[N] c := by
  induction N generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ]
    exact (ih (sdChain k E c)).trans (Function.iterate_succ_apply (sdChain k E) n c).symm

/-- Iterated subdivision commutes with the boundary. -/
theorem boundary_sdChain_iterate {k : ℕ} {E : Type*} [TopologicalSpace E]
    (N : ℕ) (c : Chain (k + 1) E) :
    boundary k ((sdChain (k + 1) E)^[N] c) = (sdChain k E)^[N] (boundary k c) := by
  induction N with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', boundary_sdChain, ih,
      (Function.iterate_succ_apply' (sdChain k E) n (boundary k c)).symm]

theorem boundary_sdHomIter_zero {E : Type*} [TopologicalSpace E] (N : ℕ) (c : Chain 0 E) :
    boundary 0 (sdHomIter 0 E N c) = (sdChain 0 E)^[N] c - c := by
  induction N with
  | zero => simp [sdHomIter]
  | succ n ih =>
    rw [sdHomIter, LinearMap.add_apply, LinearMap.comp_apply, sdh_sdChain_pow_apply, map_add, ih,
      boundary_sdHomChain_zero, Function.iterate_succ_apply']
    abel

theorem boundary_sdHomIter {k : ℕ} {E : Type*} [TopologicalSpace E]
    (N : ℕ) (c : Chain (k + 1) E) :
    boundary (k + 1) (sdHomIter (k + 1) E N c) + sdHomIter k E N (boundary k c) =
      (sdChain (k + 1) E)^[N] c - c := by
  induction N with
  | zero => simp [sdHomIter]
  | succ n ih =>
    rw [sdHomIter, sdHomIter, LinearMap.add_apply, LinearMap.add_apply,
      LinearMap.comp_apply, LinearMap.comp_apply, sdh_sdChain_pow_apply, sdh_sdChain_pow_apply,
      map_add, ← boundary_sdChain_iterate n c]
    have hstep := boundary_sdHomChain ((sdChain (k + 1) E)^[n] c)
    calc boundary (k + 1) (sdHomIter (k + 1) E n c) +
            boundary (k + 1) (sdHomChain (k + 1) E ((sdChain (k + 1) E)^[n] c)) +
            (sdHomIter k E n (boundary k c) +
              sdHomChain k E (boundary k ((sdChain (k + 1) E)^[n] c)))
        = (boundary (k + 1) (sdHomIter (k + 1) E n c) + sdHomIter k E n (boundary k c)) +
          (boundary (k + 1) (sdHomChain (k + 1) E ((sdChain (k + 1) E)^[n] c)) +
            sdHomChain k E (boundary k ((sdChain (k + 1) E)^[n] c))) := by abel
      _ = ((sdChain (k + 1) E)^[n] c - c) +
          (sdChain (k + 1) E ((sdChain (k + 1) E)^[n] c) - (sdChain (k + 1) E)^[n] c) := by
          rw [ih, hstep]
      _ = (sdChain (k + 1) E)^[n + 1] c - c := by
          rw [Function.iterate_succ_apply']
          abel

theorem isSmoothChain_sdChain_iterate {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} {c : Chain k E} (hc : IsSmoothChain c) : IsSmoothChain ((sdChain k E)^[N] c) := by
  induction N with
  | zero => exact hc
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact isSmoothChain_sdChain ih

lemma sdh_isSmoothChain_add {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c₁ c₂ : Chain k E} (h₁ : IsSmoothChain c₁) (h₂ : IsSmoothChain c₂) :
    IsSmoothChain (c₁ + c₂) := by
  intro s hs
  rw [Finsupp.add_apply] at hs
  rcases ne_or_eq (c₁ s) 0 with h | h
  · exact h₁ s h
  · rw [h, zero_add] at hs
    exact h₂ s hs

theorem isSmoothChain_sdHomIter {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} {c : Chain k E} (hc : IsSmoothChain c) : IsSmoothChain (sdHomIter k E N c) := by
  induction N with
  | zero =>
    intro s hs
    simp [sdHomIter] at hs
  | succ n ih =>
    rw [sdHomIter, LinearMap.add_apply, LinearMap.comp_apply, sdh_sdChain_pow_apply]
    exact sdh_isSmoothChain_add ih (isSmoothChain_sdHomChain (isSmoothChain_sdChain_iterate hc))

theorem chainIn_sdChain_iterate {k : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E}
    {N : ℕ} {c : Chain k E} (hc : ChainIn X c) : ChainIn X ((sdChain k E)^[N] c) := by
  induction N with
  | zero => exact hc
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact chainIn_sdChain ih

lemma sdh_chainIn_add {k : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E}
    {c₁ c₂ : Chain k E} (h₁ : ChainIn X c₁) (h₂ : ChainIn X c₂) :
    ChainIn X (c₁ + c₂) := by
  intro s hs
  rw [Finsupp.add_apply] at hs
  rcases ne_or_eq (c₁ s) 0 with h | h
  · exact h₁ s h
  · rw [h, zero_add] at hs
    exact h₂ s hs

theorem chainIn_sdHomIter {k : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E}
    {N : ℕ} {c : Chain k E} (hc : ChainIn X c) : ChainIn X (sdHomIter k E N c) := by
  induction N with
  | zero =>
    intro s hs
    simp [sdHomIter] at hs
  | succ n ih =>
    rw [sdHomIter, LinearMap.add_apply, LinearMap.comp_apply, sdh_sdChain_pow_apply]
    exact sdh_chainIn_add ih (chainIn_sdHomChain (chainIn_sdChain_iterate hc))

lemma sdh_compactSpace_barySimplex (k : ℕ) : CompactSpace (BarySimplex k) := by
  refine isCompact_iff_compactSpace.1 ?_
  have hclosed : IsClosed (_root_.stdSimplex ℝ (Fin (k + 1))) := by
    have h1 : IsClosed {f : Fin (k + 1) → ℝ | ∀ i, 0 ≤ f i} := by
      have : {f : Fin (k + 1) → ℝ | ∀ i, 0 ≤ f i} = ⋂ i : Fin (k + 1), {f | 0 ≤ f i} := by
        ext f; simp
      rw [this]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed {f : Fin (k + 1) → ℝ | ∑ i, f i = 1} :=
      isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
    exact h1.inter h2
  have hsub : _root_.stdSimplex ℝ (Fin (k + 1)) ⊆
      Set.pi Set.univ (fun _ : Fin (k + 1) => Set.Icc (0 : ℝ) 1) := by
    intro f hf i _
    refine ⟨hf.1 i, ?_⟩
    calc f i ≤ ∑ j : Fin (k + 1), f j :=
          Finset.single_le_sum (fun j _ => hf.1 j) (Finset.mem_univ i)
      _ = 1 := hf.2
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub

lemma sdh_sdChain_iterate_ne_zero {k : ℕ} {E : Type*} [TopologicalSpace E]
    (c : Chain k E) (N : ℕ) (s' : Simplex k E) (hs' : ((sdChain k E)^[N] c) s' ≠ 0) :
    ∃ s ∈ c.support, ((sdChain k E)^[N] (Finsupp.single s 1)) s' ≠ 0 := by
  by_contra h
  push Not at h
  apply hs'
  rw [← Finsupp.sum_single c, Finsupp.sum, ← sdh_sdChain_pow_apply, map_sum,
    Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun s hs => ?_
  rw [single_eq_smul, map_smul, sdh_sdChain_pow_apply, Finsupp.smul_apply, smul_eq_mul,
    h s hs, mul_zero]

/-- Iterated barycentric subdivision makes every simplex of a chain arbitrarily small. -/
theorem exists_sdChain_iterate_small {k : ℕ} {E : Type*} [NormedAddCommGroup E]
    (c : Chain k E) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ s' : Simplex k E, ((sdChain k E)^[N] c) s' ≠ 0 →
      ∀ t t' : BarySimplex k, ‖s' t - s' t'‖ < ε := by
  have : CompactSpace (BarySimplex k) := sdh_compactSpace_barySimplex k
  have hδ_exists : ∃ δ : ℝ, 0 < δ ∧
      ∀ s ∈ c.support, ∀ t t' : BarySimplex k, dist t t' < δ → ‖s t - s t'‖ < ε := by
    by_cases hne : c.support.Nonempty
    · have hs_uc : ∀ s : Simplex k E, ∃ δ > 0,
          ∀ t t' : BarySimplex k, dist t t' < δ → ‖s t - s t'‖ < ε := by
        intro s
        have huc := CompactSpace.uniformContinuous_of_continuous s.continuous
        obtain ⟨δ, hδ0, hδ⟩ := Metric.uniformContinuous_iff.1 huc ε hε
        exact ⟨δ, hδ0, fun t t' ht => by simpa [dist_eq_norm] using hδ ht⟩
      choose δ hδ0 hδ using hs_uc
      refine ⟨c.support.inf' hne δ, (Finset.lt_inf'_iff hne).2 fun s _ => hδ0 s, ?_⟩
      intro s hs t t' htt'
      exact hδ s t t' (htt'.trans_le (Finset.inf'_le δ hs))
    · refine ⟨1, zero_lt_one, fun s hs => (hne ⟨s, hs⟩).elim⟩
  obtain ⟨δ, hδ0, hδ⟩ := hδ_exists
  obtain ⟨N, hN⟩ := ((tendsto_order.1 (tendsto_sd_mesh k)).2 δ hδ0).exists
  refine ⟨N, fun s' hs' t t' => ?_⟩
  obtain ⟨s, hs_supp, hs_mesh⟩ := sdh_sdChain_iterate_ne_zero c N s' hs'
  obtain ⟨w, rfl, hw⟩ := sdChain_iterate_mesh s N s' hs_mesh
  exact hδ s hs_supp (affSimplex w t) (affSimplex w t') ((hw t t').trans_lt hN)

end SubdivisionHomotopy


/-! ## Smooth Tubular Retraction onto Smooth Projective Varieties -/

section SmoothRetraction

open scoped ContDiff Topology Manifold

/-! ### Part 1: Compactness of projective algebraic sets -/

lemma ret_eval_smul_of_isHomogeneous {σ : Type*} {R : Type*} [CommRing R] [Fintype σ]
    {f : MvPolynomial σ R} {e : ℕ} (hf : f.IsHomogeneous e) (c : R) (z : σ → R) :
    MvPolynomial.eval (c • z) f = c ^ e * MvPolynomial.eval z f := by
  classical
  simp only [MvPolynomial.eval_eq, Pi.smul_apply, smul_eq_mul, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : ∑ i ∈ d.support, d i = e := by
    have h := hf (MvPolynomial.mem_support_iff.1 hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using h
  rw [hdeg]
  ring

lemma ret_continuous_eval {σ : Type*} [Fintype σ] (f : MvPolynomial σ ℂ) :
    Continuous (fun z : σ → ℂ => MvPolynomial.eval z f) := by
  classical
  simp only [MvPolynomial.eval_eq]
  fun_prop

lemma ret_projPt_smul {n : ℕ} {c : ℂ} (hc : c ≠ 0) (z : Fin (n + 1) → ℂ) :
    projPt (c • z) = projPt z := by
  ext ij
  simp only [projPt, Pi.smul_apply, smul_eq_mul, star_mul']
  have hcc : c * star c ≠ 0 := mul_ne_zero hc (star_ne_zero.2 hc)
  have hnum : c * z ij.1 * (star c * star (z ij.2)) = (c * star c) * (z ij.1 * star (z ij.2)) := by
    ring
  have hden : (∑ j : Fin (n + 1), c * z j * (star c * star (z j))) =
      (c * star c) * ∑ j : Fin (n + 1), z j * star (z j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hnum, hden, mul_div_mul_left _ _ hcc]

lemma ret_isCompact_of_projAlg {n : ℕ} {X : Set (HSpace n)} (hX : ProjAlg n X) :
    IsCompact X := by
  obtain ⟨eqs, hhom, hmem⟩ := hX
  let S : Set (Fin (n + 1) → ℂ) := {z | (∑ j, Complex.normSq (z j)) = 1}
  have hS_closed : IsClosed S :=
    isClosed_eq (continuous_finsetSum _ fun j _ => Complex.continuous_normSq.comp (continuous_apply j))
      continuous_const
  have hS_bdd : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Fin (n + 1) → ℂ)]
    refine ⟨1, fun z hz => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    have hj : ‖z j‖ ^ 2 ≤ 1 := by
      rw [← Complex.normSq_eq_norm_sq, ← hz]
      exact Finset.single_le_sum (fun k _ => Complex.normSq_nonneg (z k)) (Finset.mem_univ j)
    nlinarith [norm_nonneg (z j)]
  have hS_compact : IsCompact S := Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd
  let Z : Set (Fin (n + 1) → ℂ) := S ∩ ⋂ f ∈ eqs, {z | MvPolynomial.eval z f = 0}
  have hZ_closed : IsClosed Z := by
    refine hS_closed.inter (isClosed_biInter fun f _ => ?_)
    exact isClosed_eq (ret_continuous_eval f) continuous_const
  have hZ_compact : IsCompact Z := hS_compact.of_isClosed_subset hZ_closed inter_subset_left
  have hproj_cont : ContinuousOn (projPt (n := n)) S := by
    intro z hz
    have hden : (∑ j : Fin (n + 1), z j * star (z j)) ≠ 0 := by
      have h1 : (∑ j : Fin (n + 1), z j * star (z j)) = ((∑ j, Complex.normSq (z j) : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        exact Complex.mul_conj (z j)
      rw [h1, hz]
      simp
    refine ContinuousAt.continuousWithinAt ?_
    refine continuousAt_pi.2 fun ij => ?_
    refine ContinuousAt.div ?_ ?_ hden
    · exact (continuous_apply ij.1).continuousAt.mul
        ((continuous_star.comp (continuous_apply ij.2)).continuousAt)
    · exact (continuous_finsetSum _ fun j _ =>
        (continuous_apply j).mul (continuous_star.comp (continuous_apply j))).continuousAt
  have himg : projPt '' Z = X := by
    ext x
    rw [hmem]
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hz0 : z ≠ 0 := by
        intro h0
        have hsum := hz.1
        simp [S, h0] at hsum
      refine ⟨z, hz0, rfl, fun f hf => ?_⟩
      have := hz.2
      simp only [mem_iInter, mem_ofPred_eq] at this
      exact this f hf
    · rintro ⟨z, hz0, rfl, heq⟩
      have hpos : 0 < ∑ j : Fin (n + 1), Complex.normSq (z j) := by
        obtain ⟨j, hj⟩ := Function.ne_iff.1 hz0
        have hjpos : 0 < Complex.normSq (z j) := Complex.normSq_pos.2 hj
        exact lt_of_lt_of_le hjpos
          (Finset.single_le_sum (fun k _ => Complex.normSq_nonneg (z k)) (Finset.mem_univ j))
      let r : ℝ := Real.sqrt (∑ j, Complex.normSq (z j))
      have hr : 0 < r := Real.sqrt_pos.2 hpos
      let c : ℂ := ((r⁻¹ : ℝ) : ℂ)
      have hc : c ≠ 0 := Complex.ofReal_ne_zero.2 (inv_ne_zero hr.ne')
      refine ⟨c • z, ⟨?_, ?_⟩, ret_projPt_smul hc z⟩
      · simp only [S, mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, Complex.normSq_mul,
          Complex.normSq_ofReal, ← Finset.mul_sum, c]
        have hr2 : r * r = ∑ j, Complex.normSq (z j) := Real.mul_self_sqrt hpos.le
        rw [← hr2]
        field_simp [hr.ne']
      · simp only [mem_iInter, mem_ofPred_eq]
        intro f hf
        obtain ⟨e, he⟩ := hhom f hf
        rw [ret_eval_smul_of_isHomogeneous he, heq f hf, mul_zero]
  rw [← himg]
  exact hZ_compact.image_of_continuousOn (hproj_cont.mono inter_subset_left)

/-! ### Part 2: Smooth Frobenius inner product on `HSpace n` -/

def ret_frobInner {n : ℕ} (A B : HSpace n) : ℝ :=
  ∑ ij : Fin (n + 1) × Fin (n + 1), ((A ij).re * (B ij).re + (A ij).im * (B ij).im)

def ret_frobSq {n : ℕ} (A : HSpace n) : ℝ := ret_frobInner A A

noncomputable def ret_frobDist {n : ℕ} (A B : HSpace n) : ℝ := Real.sqrt (ret_frobSq (A - B))

lemma ret_frobInner_symm {n : ℕ} (A B : HSpace n) : ret_frobInner A B = ret_frobInner B A := by
  simp only [ret_frobInner]
  refine Finset.sum_congr rfl fun ij _ => by ring

lemma ret_frobInner_add_left {n : ℕ} (A B C : HSpace n) :
    ret_frobInner (A + B) C = ret_frobInner A C + ret_frobInner B C := by
  simp only [ret_frobInner, Pi.add_apply, Complex.add_re, Complex.add_im]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ij _ => by ring

lemma ret_frobInner_add_right {n : ℕ} (A B C : HSpace n) :
    ret_frobInner A (B + C) = ret_frobInner A B + ret_frobInner A C := by
  rw [ret_frobInner_symm, ret_frobInner_add_left, ret_frobInner_symm B A, ret_frobInner_symm C A]

lemma ret_frobInner_sub_left {n : ℕ} (A B C : HSpace n) :
    ret_frobInner (A - B) C = ret_frobInner A C - ret_frobInner B C := by
  simp only [ret_frobInner, Pi.sub_apply, Complex.sub_re, Complex.sub_im]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ij _ => by ring

lemma ret_frobInner_smul_left {n : ℕ} (r : ℝ) (A B : HSpace n) :
    ret_frobInner (r • A) B = r * ret_frobInner A B := by
  simp only [ret_frobInner, Pi.smul_apply, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_im]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ij _ => by ring

lemma ret_frobInner_smul_right {n : ℕ} (r : ℝ) (A B : HSpace n) :
    ret_frobInner A (r • B) = r * ret_frobInner A B := by
  rw [ret_frobInner_symm, ret_frobInner_smul_left, ret_frobInner_symm]

lemma ret_frobInner_zero_left {n : ℕ} (B : HSpace n) : ret_frobInner 0 B = 0 := by
  simp [ret_frobInner]

lemma ret_frobInner_zero_right {n : ℕ} (A : HSpace n) : ret_frobInner A 0 = 0 := by
  simp [ret_frobInner]

lemma ret_frobSq_nonneg {n : ℕ} (A : HSpace n) : 0 ≤ ret_frobSq A := by
  refine Finset.sum_nonneg fun ij _ => add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

lemma ret_frobSq_eq_zero {n : ℕ} (A : HSpace n) : ret_frobSq A = 0 ↔ A = 0 := by
  constructor
  · intro h
    have h' : ∑ ij : Fin (n + 1) × Fin (n + 1), ((A ij).re * (A ij).re + (A ij).im * (A ij).im) = 0 := h
    have hsum := (Finset.sum_eq_zero_iff_of_nonneg fun ij _ =>
      add_nonneg (mul_self_nonneg (A ij).re) (mul_self_nonneg (A ij).im)).1 h'
    have hre : ∀ ij, (A ij).re = 0 := fun ij => by
      have hij := hsum ij (Finset.mem_univ ij)
      nlinarith [mul_self_nonneg (A ij).re, mul_self_nonneg (A ij).im]
    have him : ∀ ij, (A ij).im = 0 := fun ij => by
      have hij := hsum ij (Finset.mem_univ ij)
      nlinarith [mul_self_nonneg (A ij).re, mul_self_nonneg (A ij).im]
    exact funext fun ij => Complex.ext (hre ij) (him ij)
  · rintro rfl
    simp [ret_frobSq, ret_frobInner]

lemma ret_frobInner_sq_le {n : ℕ} (A B : HSpace n) :
    ret_frobInner A B ^ 2 ≤ ret_frobSq A * ret_frobSq B := by
  let f : (Fin (n + 1) × Fin (n + 1)) × Bool → ℝ := fun p =>
    if p.2 then (A p.1).re else (A p.1).im
  let g : (Fin (n + 1) × Fin (n + 1)) × Bool → ℝ := fun p =>
    if p.2 then (B p.1).re else (B p.1).im
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  have h1 : ∑ p : (Fin (n + 1) × Fin (n + 1)) × Bool, f p * g p = ret_frobInner A B := by
    rw [Fintype.sum_prod_type]
    simp only [f, g, Fintype.sum_bool, ret_frobInner]
    rfl
  have h2 : ∑ p : (Fin (n + 1) × Fin (n + 1)) × Bool, f p ^ 2 = ret_frobSq A := by
    rw [Fintype.sum_prod_type]
    simp only [f, Fintype.sum_bool, ret_frobSq, ret_frobInner, sq]
    rfl
  have h3 : ∑ p : (Fin (n + 1) × Fin (n + 1)) × Bool, g p ^ 2 = ret_frobSq B := by
    rw [Fintype.sum_prod_type]
    simp only [g, Fintype.sum_bool, ret_frobSq, ret_frobInner, sq]
    rfl
  rwa [h1, h2, h3] at h

lemma ret_frobDist_nonneg {n : ℕ} (A B : HSpace n) : 0 ≤ ret_frobDist A B :=
  Real.sqrt_nonneg _

lemma ret_frobDist_self {n : ℕ} (A : HSpace n) : ret_frobDist A A = 0 := by
  simp [ret_frobDist, ret_frobSq, ret_frobInner]

lemma ret_frobDist_symm {n : ℕ} (A B : HSpace n) : ret_frobDist A B = ret_frobDist B A := by
  simp only [ret_frobDist]
  congr 1
  simp only [ret_frobSq, ret_frobInner, Pi.sub_apply, Complex.sub_re, Complex.sub_im]
  refine Finset.sum_congr rfl fun ij _ => by ring

lemma ret_frobDist_triangle {n : ℕ} (A B C : HSpace n) :
    ret_frobDist A C ≤ ret_frobDist A B + ret_frobDist B C := by
  unfold ret_frobDist
  rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  refine Real.sqrt_le_sqrt ?_
  have hsub : A - C = (A - B) + (B - C) := by abel
  rw [hsub]
  have hexp : ret_frobSq ((A - B) + (B - C)) =
      ret_frobSq (A - B) + 2 * ret_frobInner (A - B) (B - C) + ret_frobSq (B - C) := by
    simp only [ret_frobSq]
    rw [ret_frobInner_add_left, ret_frobInner_add_right, ret_frobInner_add_right,
      ret_frobInner_symm (B - C) (A - B)]
    ring
  have hcs : ret_frobInner (A - B) (B - C) ≤ Real.sqrt (ret_frobSq (A - B)) * Real.sqrt (ret_frobSq (B - C)) := by
    have hsq := ret_frobInner_sq_le (A - B) (B - C)
    rw [← Real.sqrt_mul (ret_frobSq_nonneg (A - B))]
    exact Real.le_sqrt_of_sq_le hsq
  calc
    ret_frobSq ((A - B) + (B - C))
        = ret_frobSq (A - B) + 2 * ret_frobInner (A - B) (B - C) + ret_frobSq (B - C) := hexp
    _ ≤ ret_frobSq (A - B) + 2 * (Real.sqrt (ret_frobSq (A - B)) * Real.sqrt (ret_frobSq (B - C))) +
        ret_frobSq (B - C) := by linarith
    _ = (Real.sqrt (ret_frobSq (A - B)) + Real.sqrt (ret_frobSq (B - C))) ^ 2 := by
        rw [add_sq, Real.sq_sqrt (ret_frobSq_nonneg _), Real.sq_sqrt (ret_frobSq_nonneg _)]
        ring

lemma ret_norm_sq_le_frobSq {n : ℕ} (A : HSpace n) : ‖A‖ ^ 2 ≤ ret_frobSq A := by
  have hle : ‖A‖ ≤ Real.sqrt (ret_frobSq A) := by
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro ij
    rw [← Real.sqrt_sq (norm_nonneg (A ij))]
    refine Real.sqrt_le_sqrt ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq]
    have hle_sum : (A ij).re * (A ij).re + (A ij).im * (A ij).im ≤ ret_frobSq A :=
      Finset.single_le_sum (f := fun kl => (A kl).re * (A kl).re + (A kl).im * (A kl).im)
        (fun kl _ => add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
        (Finset.mem_univ ij)
    change (A ij).re ^ 2 + (A ij).im ^ 2 ≤ _
    linarith [sq (A ij).re, sq (A ij).im]
  calc
    ‖A‖ ^ 2 ≤ (Real.sqrt (ret_frobSq A)) ^ 2 := by gcongr
    _ = ret_frobSq A := Real.sq_sqrt (ret_frobSq_nonneg A)

lemma ret_frobSq_le_norm_sq {n : ℕ} (A : HSpace n) :
    ret_frobSq A ≤ ((n + 1 : ℕ) ^ 2 : ℝ) * ‖A‖ ^ 2 := by
  have hterm : ∀ ij : Fin (n + 1) × Fin (n + 1),
      (A ij).re * (A ij).re + (A ij).im * (A ij).im ≤ ‖A‖ ^ 2 := by
    intro ij
    have h1 : (A ij).re * (A ij).re + (A ij).im * (A ij).im = ‖A ij‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    rw [h1]
    have h2 : ‖A ij‖ ≤ ‖A‖ := norm_le_pi_norm A ij
    gcongr
  calc
    ret_frobSq A = ∑ ij : Fin (n + 1) × Fin (n + 1), ((A ij).re * (A ij).re + (A ij).im * (A ij).im) := rfl
    _ ≤ ∑ _ij : Fin (n + 1) × Fin (n + 1), ‖A‖ ^ 2 := Finset.sum_le_sum fun ij _ => hterm ij
    _ = ((n + 1 : ℕ) ^ 2 : ℝ) * ‖A‖ ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul, sq]

lemma ret_norm_sub_le_frobDist {n : ℕ} (A B : HSpace n) : ‖A - B‖ ≤ ret_frobDist A B := by
  rw [ret_frobDist, ← Real.sqrt_sq (norm_nonneg (A - B))]
  exact Real.sqrt_le_sqrt (ret_norm_sq_le_frobSq (A - B))

lemma ret_frobDist_le_norm_sub {n : ℕ} (A B : HSpace n) :
    ret_frobDist A B ≤ ((n + 1 : ℕ) : ℝ) * ‖A - B‖ := by
  rw [ret_frobDist, ← Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg (A - B)))]
  refine Real.sqrt_le_sqrt ?_
  calc
    ret_frobSq (A - B) ≤ ((n + 1 : ℕ) ^ 2 : ℝ) * ‖A - B‖ ^ 2 := ret_frobSq_le_norm_sq (A - B)
    _ = (((n + 1 : ℕ) : ℝ) * ‖A - B‖) ^ 2 := by ring

lemma ret_continuous_frobDist_left {n : ℕ} (x₀ : HSpace n) :
    Continuous (fun y => ret_frobDist y x₀) := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨ε / ((n + 1 : ℕ) : ℝ), div_pos hε (by positivity), fun {y'} hy' => ?_⟩
  rw [Real.dist_eq, abs_sub_lt_iff]
  have h1 : ret_frobDist y' x₀ - ret_frobDist y x₀ ≤ ret_frobDist y' y := by
    linarith [ret_frobDist_triangle y' y x₀]
  have h2 : ret_frobDist y x₀ - ret_frobDist y' x₀ ≤ ret_frobDist y' y := by
    linarith [ret_frobDist_triangle y y' x₀, ret_frobDist_symm y y']
  have h3 : ret_frobDist y' y < ε := by
    calc
      ret_frobDist y' y ≤ ((n + 1 : ℕ) : ℝ) * ‖y' - y‖ := ret_frobDist_le_norm_sub y' y
      _ < ((n + 1 : ℕ) : ℝ) * (ε / ((n + 1 : ℕ) : ℝ)) := by
          gcongr
          simpa [dist_eq_norm] using hy'
      _ = ε := by field_simp
  exact ⟨by linarith, by linarith⟩

lemma ret_isBoundedBilinearMap_frobInner (n : ℕ) :
    IsBoundedBilinearMap ℝ (fun p : HSpace n × HSpace n => ret_frobInner p.1 p.2) where
  add_left := ret_frobInner_add_left
  smul_left := ret_frobInner_smul_left
  add_right := ret_frobInner_add_right
  smul_right := ret_frobInner_smul_right
  bound := by
    refine ⟨((n + 1 : ℕ) : ℝ) ^ 2, by positivity, fun A B => ?_⟩
    rw [Real.norm_eq_abs]
    have hsq : |ret_frobInner A B| ^ 2 ≤ (((n + 1 : ℕ) : ℝ) ^ 2 * ‖A‖ * ‖B‖) ^ 2 := by
      rw [sq_abs]
      calc
        ret_frobInner A B ^ 2 ≤ ret_frobSq A * ret_frobSq B := ret_frobInner_sq_le A B
        _ ≤ (((n + 1 : ℕ) ^ 2 : ℝ) * ‖A‖ ^ 2) * (((n + 1 : ℕ) ^ 2 : ℝ) * ‖B‖ ^ 2) :=
          mul_le_mul (ret_frobSq_le_norm_sq A) (ret_frobSq_le_norm_sq B)
            (ret_frobSq_nonneg B) (by positivity)
        _ = (((n + 1 : ℕ) : ℝ) ^ 2 * ‖A‖ * ‖B‖) ^ 2 := by ring
    exact le_of_sq_le_sq hsq (by positivity)

lemma ret_contDiff_frobInner {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ∞ω} {a b : E → HSpace n} {s : Set E}
    (ha : ContDiffOn ℝ m a s) (hb : ContDiffOn ℝ m b s) :
    ContDiffOn ℝ m (fun x => ret_frobInner (a x) (b x)) s :=
  (ret_isBoundedBilinearMap_frobInner n).contDiff.comp_contDiffOn (ha.prodMk hb)

lemma ret_hasFDerivAt_frobInner {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : E → HSpace n} {a' b' : E →L[ℝ] HSpace n} {x : E}
    (ha : HasFDerivAt a a' x) (hb : HasFDerivAt b b' x) :
    HasFDerivAt (fun y => ret_frobInner (a y) (b y))
      ((ret_isBoundedBilinearMap_frobInner n).deriv (a x, b x) ∘L a'.prod b') x :=
  by
  simpa only [Function.comp_def] using
    ((ret_isBoundedBilinearMap_frobInner n).hasFDerivAt (a x, b x)).comp x (ha.prodMk hb)

/-! ### Part 2.5: Multivariable holomorphic functions are smooth -/

lemma ret_circleMap_sub_ne_zero {c w z : ℂ} {R : ℝ} (hw : w ∈ Metric.ball c R)
    (hz : z ∈ Metric.sphere c R) : z - w ≠ 0 := by
  intro h
  have heq : z = w := sub_eq_zero.1 h
  subst heq
  rw [Metric.mem_sphere] at hz
  rw [Metric.mem_ball] at hw
  linarith

lemma ret_torusIntegrable_cauchyKernel {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {c u : Fin d → ℂ} {R : ℝ} (hR : 0 < R) (hu : u ∈ Metric.ball c R)
    {g : (Fin d → ℂ) → E} (hg : ContinuousOn g (Metric.closedBall c R)) :
    TorusIntegrable (fun ζ => (∏ j : Fin d, (ζ j - u j)⁻¹) • g ζ) c (fun _ => R) := by
  rw [TorusIntegrable]
  refine ContinuousOn.integrableOn_Icc ?_
  have hcont_t : Continuous (torusMap c (fun _ => R)) := by
    refine continuous_pi fun j => ?_
    exact (continuous_circleMap (c j) R).comp (continuous_apply j)
  have hmap : MapsTo (torusMap c (fun _ => R)) (Icc (0 : Fin d → ℝ) (fun _ => 2 * Real.pi))
      (Metric.closedBall c R) := by
    intro θ _
    rw [Metric.mem_closedBall, dist_pi_le_iff hR.le]
    intro j
    exact Metric.sphere_subset_closedBall (circleMap_mem_sphere (c j) hR.le (θ j))
  have hcont_g : ContinuousOn (fun θ => g (torusMap c (fun _ => R) θ))
      (Icc (0 : Fin d → ℝ) (fun _ => 2 * Real.pi)) :=
    hg.comp hcont_t.continuousOn hmap
  refine ContinuousOn.smul ?_ hcont_g
  refine continuousOn_finsetProd Finset.univ fun j _ => ?_
  refine ContinuousOn.inv₀ ?_ fun θ _ => ?_
  · exact ((continuous_apply j).comp hcont_t).continuousOn.sub continuousOn_const
  · refine ret_circleMap_sub_ne_zero (c := c j) (R := R) ?_ (circleMap_mem_sphere (c j) hR.le (θ j))
    rw [Metric.mem_ball, dist_pi_lt_iff hR] at hu
    exact hu j

lemma ret_cauchyFormula : ∀ (d : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {c u : Fin d → ℂ} {R : ℝ} (_hR : 0 < R)
    {g : (Fin d → ℂ) → E} (_hg : DifferentiableOn ℂ g (Metric.closedBall c R))
    (_hu : u ∈ Metric.ball c R),
    (∯ ζ in T(c, fun _ => R), (∏ j : Fin d, (ζ j - u j)⁻¹) • g ζ) =
      (2 * Real.pi * Complex.I : ℂ) ^ d • g u
  | 0, E, _, _, _, c, u, R, hR, g, hg, hu => by
    rw [torusIntegral_dim0]
    simp [Subsingleton.elim c u]
  | d + 1, E, _, _, _, c, u, R, hR, g, hg, hu => by
    have hti := ret_torusIntegrable_cauchyKernel hR hu hg.continuousOn
    rw [torusIntegral_succ hti]
    have hcongr : ∀ x ∈ Metric.sphere (c 0) R,
        (∯ y in T(c ∘ Fin.succ, (fun _ => R) ∘ Fin.succ),
          (∏ j : Fin (d + 1), (Fin.cons (α := fun _ => ℂ) x y j - u j)⁻¹) •
            g (Fin.cons x y)) =
        (x - u 0)⁻¹ • ((2 * Real.pi * Complex.I : ℂ) ^ d • g (Fin.cons x (u ∘ Fin.succ))) := by
      intro x hx
      have hprod : ∀ y : Fin d → ℂ,
          (∏ j : Fin (d + 1), (Fin.cons (α := fun _ => ℂ) x y j - u j)⁻¹) =
            (x - u 0)⁻¹ * ∏ j : Fin d, (y j - (u ∘ Fin.succ) j)⁻¹ := by
        intro y
        rw [Fin.prod_univ_succ]
        rfl
      simp_rw [hprod, ← smul_smul, torusIntegral_smul]
      congr 1
      refine ret_cauchyFormula d hR (g := fun y => g (Fin.cons x y)) ?_ ?_
      · have hcomp : DifferentiableOn ℂ (fun y : Fin d → ℂ => Fin.cons (α := fun _ => ℂ) x y)
            (Metric.closedBall (c ∘ Fin.succ) R) := by
          intro y _
          have hd : DifferentiableAt ℂ (fun y : Fin d → ℂ => Fin.cons (α := fun _ => ℂ) x y) y := by
            refine differentiableAt_pi.2 fun j => Fin.cases ?_ ?_ j
            · exact differentiableAt_const x
            · intro k; exact differentiableAt_apply k y
          exact hd.differentiableWithinAt
        refine hg.comp hcomp fun y hy => ?_
        rw [Metric.mem_closedBall, dist_pi_le_iff hR.le]
        intro j
        refine Fin.cases ?_ ?_ j
        · rw [Fin.cons_zero]
          exact le_of_eq (by simpa [Metric.mem_sphere, dist_eq_norm] using hx)
        · intro k
          rw [Fin.cons_succ]
          rw [Metric.mem_closedBall, dist_pi_le_iff hR.le] at hy
          exact hy k
      · rw [Metric.mem_ball, dist_pi_lt_iff hR] at hu ⊢
        intro k
        exact hu k.succ
    have hcircle_eq :
        (∮ x in C(c 0, R), ∯ y in T(c ∘ Fin.succ, (fun _ => R) ∘ Fin.succ),
          (∏ j : Fin (d + 1), (Fin.cons (α := fun _ => ℂ) x y j - u j)⁻¹) •
            g (Fin.cons x y)) =
        ∮ x in C(c 0, R), (x - u 0)⁻¹ •
          ((2 * Real.pi * Complex.I : ℂ) ^ d • g (Fin.cons x (u ∘ Fin.succ))) := by
      refine circleIntegral.integral_congr hR.le fun x hx => hcongr x hx
    rw [hcircle_eq]
    have hpull :
        (∮ x in C(c 0, R), (x - u 0)⁻¹ •
          ((2 * Real.pi * Complex.I : ℂ) ^ d • g (Fin.cons x (u ∘ Fin.succ)))) =
        (2 * Real.pi * Complex.I : ℂ) ^ d •
          ∮ x in C(c 0, R), (x - u 0)⁻¹ • g (Fin.cons x (u ∘ Fin.succ)) := by
      simp_rw [smul_comm ((_ - u 0)⁻¹) ((2 * Real.pi * Complex.I : ℂ) ^ d),
        circleIntegral.integral_smul]
    rw [hpull]
    have hd1 : DifferentiableOn ℂ (fun x : ℂ => g (Fin.cons x (u ∘ Fin.succ)))
        (Metric.closedBall (c 0) R) := by
      have hcomp : DifferentiableOn ℂ (fun x : ℂ => Fin.cons (α := fun _ => ℂ) x (u ∘ Fin.succ))
          (Metric.closedBall (c 0) R) := by
        intro x _
        have hd : DifferentiableAt ℂ (fun x : ℂ => Fin.cons (α := fun _ => ℂ) x (u ∘ Fin.succ)) x := by
          refine differentiableAt_pi.2 fun j => Fin.cases ?_ ?_ j
          · exact differentiableAt_id
          · intro k; exact differentiableAt_const _
        exact hd.differentiableWithinAt
      refine hg.comp hcomp fun x hx => ?_
      rw [Metric.mem_closedBall, dist_pi_le_iff hR.le]
      intro j
      refine Fin.cases ?_ ?_ j
      · simpa [Metric.mem_closedBall] using hx
      · intro k
        rw [Metric.mem_ball, dist_pi_lt_iff hR] at hu
        exact (hu k.succ).le
    have hu0 : u 0 ∈ Metric.ball (c 0) R := by
      rw [Metric.mem_ball, dist_pi_lt_iff hR] at hu
      exact hu 0
    rw [hd1.circleIntegral_sub_inv_smul hu0]
    have hcons : Fin.cons (u 0) (u ∘ Fin.succ) = u := by
      ext j
      refine Fin.cases rfl (fun k => rfl) j
    rw [hcons, smul_smul, ← pow_succ]

noncomputable def ret_cauchyInt {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : (Fin d → ℝ) → E) (c : Fin d → ℂ) (R : ℝ) (α : Fin d → ℕ) (u : Fin d → ℂ) : E :=
  ∫ θ in Icc (0 : Fin d → ℝ) (fun _ => 2 * Real.pi),
    (∏ j : Fin d, (circleMap (c j) R (θ j) - u j)⁻¹ ^ (α j + 1)) • v θ

lemma ret_hasDerivAt_inv_pow {z w₀ : ℂ} (hne : z - w₀ ≠ 0) (m : ℕ) :
    HasDerivAt (fun w => (z - w)⁻¹ ^ (m + 1))
      (((m + 1 : ℕ) : ℂ) * (z - w₀)⁻¹ ^ (m + 2)) w₀ := by
  have hsub : HasDerivAt (fun w => z - w) (-1) w₀ := (hasDerivAt_id w₀).const_sub z
  have hinv := hsub.inv hne
  have hinv' : HasDerivAt (fun w => (z - w)⁻¹) ((z - w₀)⁻¹ ^ 2) w₀ := by
    refine hinv.congr_deriv ?_
    simp [sq, div_eq_mul_inv]
  have hpow := hinv'.pow (m + 1)
  refine hpow.congr_deriv ?_
  push_cast
  ring

lemma ret_hasFDerivAt_kernel {d : ℕ} (c u : Fin d → ℂ) (R : ℝ) (θ : Fin d → ℝ) (α : Fin d → ℕ)
    (hne : ∀ j, circleMap (c j) R (θ j) - u j ≠ 0) :
    HasFDerivAt (fun w : Fin d → ℂ => ∏ j : Fin d, (circleMap (c j) R (θ j) - w j)⁻¹ ^ (α j + 1))
      (∑ j : Fin d, (((α j + 1 : ℕ) : ℂ) *
        (∏ k : Fin d, (circleMap (c k) R (θ k) - u k)⁻¹ ^
          ((α + Pi.single (M := fun _ => ℕ) j 1) k + 1))) •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) j) u := by
  have hterm : ∀ j : Fin d,
      HasFDerivAt (fun w : Fin d → ℂ => (circleMap (c j) R (θ j) - w j)⁻¹ ^ (α j + 1))
        ((((α j + 1 : ℕ) : ℂ) * (circleMap (c j) R (θ j) - u j)⁻¹ ^ (α j + 2)) •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) j) u := by
    intro j
    have hd := ret_hasDerivAt_inv_pow (hne j) (α j)
    exact hd.comp_hasFDerivAt u (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) j).hasFDerivAt
  have hprod := HasFDerivAt.finsetProd (u := Finset.univ) fun j _ => hterm j
  refine hprod.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hsplit : (∏ k ∈ Finset.univ.erase j,
      (circleMap (c k) R (θ k) - u k)⁻¹ ^ (α k + 1)) *
      (((α j + 1 : ℕ) : ℂ) * (circleMap (c j) R (θ j) - u j)⁻¹ ^ (α j + 2)) =
      ((α j + 1 : ℕ) : ℂ) *
        ∏ k : Fin d, (circleMap (c k) R (θ k) - u k)⁻¹ ^
          ((α + Pi.single (M := fun _ => ℕ) j 1) k + 1) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    have hpow_j : (α + Pi.single (M := fun _ => ℕ) j 1) j + 1 = α j + 2 := by
      simp [Pi.single_eq_same]
    have hprod_eq : ∏ k ∈ Finset.univ.erase j,
        (circleMap (c k) R (θ k) - u k)⁻¹ ^ ((α + Pi.single (M := fun _ => ℕ) j 1) k + 1) =
        ∏ k ∈ Finset.univ.erase j, (circleMap (c k) R (θ k) - u k)⁻¹ ^ (α k + 1) := by
      refine Finset.prod_congr rfl fun k hk => ?_
      have hne_kj : k ≠ j := (Finset.mem_erase.1 hk).1
      simp [Pi.single_eq_of_ne hne_kj]
    rw [hpow_j, hprod_eq]
    ring
  calc
    (∏ k ∈ Finset.univ.erase j, (circleMap (c k) R (θ k) - u k)⁻¹ ^ (α k + 1)) *
        (((α j + 1 : ℕ) : ℂ) * (circleMap (c j) R (θ j) - u j)⁻¹ ^ (α j + 2) * v j) =
      ((∏ k ∈ Finset.univ.erase j, (circleMap (c k) R (θ k) - u k)⁻¹ ^ (α k + 1)) *
        (((α j + 1 : ℕ) : ℂ) * (circleMap (c j) R (θ j) - u j)⁻¹ ^ (α j + 2))) * v j := by ring
    _ = _ := by rw [hsplit]

lemma ret_circleMap_sub_norm_ge {c w : ℂ} {R : ℝ} (hR : 0 < R) (hw : w ∈ Metric.ball c (R / 2))
    (θ : ℝ) : R / 2 ≤ ‖circleMap c R θ - w‖ := by
  have h1 : ‖circleMap c R θ - c‖ = R := by
    simpa [dist_eq_norm] using circleMap_mem_sphere c hR.le θ
  have h2 : ‖w - c‖ < R / 2 := by
    simpa [Metric.mem_ball, dist_eq_norm] using hw
  have htri : ‖circleMap c R θ - c‖ ≤ ‖circleMap c R θ - w‖ + ‖w - c‖ := by
    calc
      ‖circleMap c R θ - c‖ = ‖(circleMap c R θ - w) + (w - c)‖ := by ring_nf
      _ ≤ ‖circleMap c R θ - w‖ + ‖w - c‖ := norm_add_le _ _
  linarith

lemma ret_cauchyInt_integrable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {v : (Fin d → ℝ) → E} (hv : ContinuousOn v (Icc 0 (fun _ => 2 * Real.pi)))
    {c u : Fin d → ℂ} {R : ℝ} (hR : 0 < R) (hu : u ∈ Metric.ball c (R / 2)) (α : Fin d → ℕ) :
    IntegrableOn (fun θ => (∏ j : Fin d, (circleMap (c j) R (θ j) - u j)⁻¹ ^ (α j + 1)) • v θ)
      (Icc (0 : Fin d → ℝ) (fun _ => 2 * Real.pi)) volume := by
  refine ContinuousOn.integrableOn_Icc ?_
  refine ContinuousOn.smul ?_ hv
  refine continuousOn_finsetProd Finset.univ fun j _ => ?_
  refine ContinuousOn.pow (ContinuousOn.inv₀ ?_ fun θ _ => ?_) (α j + 1)
  · exact ((continuous_circleMap (c j) R).comp (continuous_apply j)).continuousOn.sub
      continuousOn_const
  · rw [Metric.mem_ball, dist_pi_lt_iff (half_pos hR)] at hu
    have hge := ret_circleMap_sub_norm_ge hR (hu j) (θ j)
    intro h0
    rw [h0, norm_zero] at hge
    linarith

lemma ret_hasFDerivAt_cauchyInt {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E]
    {v : (Fin d → ℝ) → E} (hv : ContinuousOn v (Icc 0 (fun _ => 2 * Real.pi)))
    {c u : Fin d → ℂ} {R : ℝ} (hR : 0 < R) (hu : u ∈ Metric.ball c (R / 2)) (α : Fin d → ℕ) :
    HasFDerivAt (ret_cauchyInt v c R α)
      (∑ j : Fin d, (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) j).smulRight
        (((α j + 1 : ℕ) : ℂ) • ret_cauchyInt v c R (α + Pi.single (M := fun _ => ℕ) j 1) u))
      u := by
  let μ := volume.restrict (Icc (0 : Fin d → ℝ) (fun _ => 2 * Real.pi))
  let F : (Fin d → ℂ) → (Fin d → ℝ) → E := fun w θ =>
    (∏ j : Fin d, (circleMap (c j) R (θ j) - w j)⁻¹ ^ (α j + 1)) • v θ
  let F' : (Fin d → ℂ) → (Fin d → ℝ) → (Fin d → ℂ) →L[ℂ] E := fun w θ =>
    ∑ j : Fin d, (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) j).smulRight
      ((((α j + 1 : ℕ) : ℂ) *
        (∏ k : Fin d, (circleMap (c k) R (θ k) - w k)⁻¹ ^
          ((α + Pi.single (M := fun _ => ℕ) j 1) k + 1))) • v θ)
  have hM : ∃ M : ℝ, 0 ≤ M ∧ ∀ θ ∈ Icc (0 : Fin d → ℝ) (fun _ => 2 * Real.pi), ‖v θ‖ ≤ M := by
    obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hv.norm).bddAbove
    refine ⟨max M 0, le_max_right _ _, fun θ hθ => ?_⟩
    exact le_trans (hM ⟨θ, hθ, rfl⟩) (le_max_left _ _)
  obtain ⟨M, hM0, hM⟩ := hM
  let C : ℝ := ∑ j : Fin d, ((α j + 1 : ℕ) : ℝ) * (2 / R) ^ ((∑ k : Fin d, α k) + d + 1) * M
  have hball_mem : Metric.ball c (R / 2) ∈ 𝓝 u := Metric.isOpen_ball.mem_nhds hu
  have hF_meas : ∀ᶠ w in 𝓝 u, AEStronglyMeasurable (F w) μ :=
    Filter.eventually_of_mem hball_mem fun w hw => (ret_cauchyInt_integrable hv hR hw α).aestronglyMeasurable
  have hF_int : Integrable (F u) μ := ret_cauchyInt_integrable hv hR hu α
  have hF'_meas : AEStronglyMeasurable (F' u) μ := by
    have hcont : ContinuousOn (F' u) (Icc (0 : Fin d → ℝ) (fun _ => 2 * Real.pi)) := by
      refine continuousOn_finsetSum Finset.univ fun j _ => ?_
      have hsmul : ContinuousOn (fun θ =>
          ((((α j + 1 : ℕ) : ℂ) *
            (∏ k : Fin d, (circleMap (c k) R (θ k) - u k)⁻¹ ^
              ((α + Pi.single (M := fun _ => ℕ) j 1) k + 1))) • v θ))
          (Icc (0 : Fin d → ℝ) (fun _ => 2 * Real.pi)) := by
        refine (ContinuousOn.mul continuousOn_const ?_).smul hv
        refine continuousOn_finsetProd Finset.univ fun k _ => ?_
        refine ContinuousOn.pow (ContinuousOn.inv₀ ?_ fun θ _ => ?_) _
        · exact ((continuous_circleMap (c k) R).comp (continuous_apply k)).continuousOn.sub
            continuousOn_const
        · rw [Metric.mem_ball, dist_pi_lt_iff (half_pos hR)] at hu
          have hge := ret_circleMap_sub_norm_ge hR (hu k) (θ k)
          intro h0; rw [h0, norm_zero] at hge; linarith
      exact (ContinuousLinearMap.smulRightL ℂ (Fin d → ℂ) E
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) j)).continuous.comp_continuousOn hsmul
    exact hcont.aestronglyMeasurable measurableSet_Icc
  have h_bound : ∀ᵐ θ ∂μ, ∀ w ∈ Metric.ball c (R / 2), ‖F' w θ‖ ≤ C := by
    rw [ae_restrict_iff' measurableSet_Icc]
    refine ae_of_all _ fun θ hθ w hw => ?_
    rw [Metric.mem_ball, dist_pi_lt_iff (half_pos hR)] at hw
    have hnorm_inv : ∀ k : Fin d, ‖(circleMap (c k) R (θ k) - w k)⁻¹‖ ≤ 2 / R := by
      intro k
      rw [norm_inv]
      have hge := ret_circleMap_sub_norm_ge hR (hw k) (θ k)
      calc
        ‖circleMap (c k) R (θ k) - w k‖⁻¹ ≤ (R / 2)⁻¹ := inv_anti₀ (half_pos hR) hge
        _ = 2 / R := by ring
    calc
      ‖F' w θ‖ ≤ ∑ j : Fin d, ‖(ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) j).smulRight
          ((((α j + 1 : ℕ) : ℂ) *
            (∏ k : Fin d, (circleMap (c k) R (θ k) - w k)⁻¹ ^
              ((α + Pi.single (M := fun _ => ℕ) j 1) k + 1))) • v θ)‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin d, ‖((((α j + 1 : ℕ) : ℂ) *
            (∏ k : Fin d, (circleMap (c k) R (θ k) - w k)⁻¹ ^
              ((α + Pi.single (M := fun _ => ℕ) j 1) k + 1))) • v θ)‖ := by
          refine Finset.sum_le_sum fun j _ => ?_
          refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z => ?_
          simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, norm_smul]
          calc
            ‖z j‖ * (‖((α j + 1 : ℕ) : ℂ) * ∏ k, (circleMap (c k) R (θ k) - w k)⁻¹ ^
                ((α + Pi.single (M := fun _ => ℕ) j 1) k + 1)‖ * ‖v θ‖)
                ≤ ‖z‖ * (‖((α j + 1 : ℕ) : ℂ) * ∏ k, (circleMap (c k) R (θ k) - w k)⁻¹ ^
                    ((α + Pi.single (M := fun _ => ℕ) j 1) k + 1)‖ * ‖v θ‖) :=
                  mul_le_mul_of_nonneg_right (norm_le_pi_norm z j)
                    (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            _ = (‖((α j + 1 : ℕ) : ℂ) * ∏ k, (circleMap (c k) R (θ k) - w k)⁻¹ ^
                    ((α + Pi.single (M := fun _ => ℕ) j 1) k + 1)‖ * ‖v θ‖) * ‖z‖ := mul_comm _ _
      _ ≤ ∑ j : Fin d, ((α j + 1 : ℕ) : ℝ) * (2 / R) ^ ((∑ k : Fin d, α k) + d + 1) * M := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_smul, norm_mul, Complex.norm_natCast, norm_prod]
          have hprod_le : (∏ k : Fin d, ‖(circleMap (c k) R (θ k) - w k)⁻¹ ^
              ((α + Pi.single (M := fun _ => ℕ) j 1) k + 1)‖) ≤
              (2 / R) ^ ((∑ k : Fin d, α k) + d + 1) := by
            have hsum_exp : ∑ k : Fin d, ((α + Pi.single (M := fun _ => ℕ) j 1) k + 1) =
                (∑ k : Fin d, α k) + d + 1 := by
              simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, smul_eq_mul, mul_one]
              have hpi : ∑ k : Fin d, (Pi.single (M := fun _ => ℕ) j 1) k = 1 := by
                rw [Finset.sum_eq_single j (fun b _ hb => Pi.single_eq_of_ne hb _)
                  (fun h => absurd (Finset.mem_univ j) h), Pi.single_eq_same]
              rw [hpi]
              ring
            rw [← hsum_exp, ← Finset.prod_pow_eq_pow_sum]
            refine Finset.prod_le_prod (fun k _ => norm_nonneg _) fun k _ => ?_
            rw [norm_pow]
            exact pow_le_pow_left₀ (norm_nonneg _) (hnorm_inv k) _
          have h1 : ((α j + 1 : ℕ) : ℝ) *
              (∏ k : Fin d, ‖(circleMap (c k) R (θ k) - w k)⁻¹ ^
                ((α + Pi.single (M := fun _ => ℕ) j 1) k + 1)‖) ≤
              ((α j + 1 : ℕ) : ℝ) * (2 / R) ^ ((∑ k : Fin d, α k) + d + 1) :=
            mul_le_mul_of_nonneg_left hprod_le (Nat.cast_nonneg _)
          calc
            ((α j + 1 : ℕ) : ℝ) *
                (∏ k : Fin d, ‖(circleMap (c k) R (θ k) - w k)⁻¹ ^
                  ((α + Pi.single (M := fun _ => ℕ) j 1) k + 1)‖) * ‖v θ‖
                ≤ (((α j + 1 : ℕ) : ℝ) * (2 / R) ^ ((∑ k : Fin d, α k) + d + 1)) * M :=
              mul_le_mul h1 (hM θ hθ) (norm_nonneg _) (by positivity)
            _ = ((α j + 1 : ℕ) : ℝ) * (2 / R) ^ ((∑ k : Fin d, α k) + d + 1) * M := by ring
      _ = C := rfl
  have hbound_int : Integrable (fun _ : Fin d → ℝ => C) μ :=
    integrableOn_const (hs := measure_Icc_lt_top.ne) (hC := by simp)
  have h_diff : ∀ᵐ θ ∂μ, ∀ w ∈ Metric.ball c (R / 2), HasFDerivAt (fun w => F w θ) (F' w θ) w := by
    rw [ae_restrict_iff' measurableSet_Icc]
    refine ae_of_all _ fun θ _ w hw => ?_
    have hne : ∀ j : Fin d, circleMap (c j) R (θ j) - w j ≠ 0 := by
      intro j
      rw [Metric.mem_ball, dist_pi_lt_iff (half_pos hR)] at hw
      have hge := ret_circleMap_sub_norm_ge hR (hw j) (θ j)
      intro h0; rw [h0, norm_zero] at hge; linarith
    have hk := ret_hasFDerivAt_kernel c w R θ α hne
    have hsmul := hk.smul_const (v θ)
    refine hsmul.congr_fderiv (ContinuousLinearMap.ext fun z => ?_)
    simp only [F', FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.smulRight_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [smul_smul, mul_comm]
  have hfderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le
    hball_mem hF_meas hF_int hF'_meas h_bound hbound_int h_diff
  have hsum_int :
      (∫ θ in Icc (0 : Fin d → ℝ) (fun _ => 2 * Real.pi), F' u θ) =
      ∑ j : Fin d, (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) j).smulRight
        (((α j + 1 : ℕ) : ℂ) • ret_cauchyInt v c R (α + Pi.single (M := fun _ => ℕ) j 1) u) := by
    have h1 : (∫ θ in Icc (0 : Fin d → ℝ) (fun _ => 2 * Real.pi), F' u θ) =
        ∑ j : Fin d, ∫ θ in Icc (0 : Fin d → ℝ) (fun _ => 2 * Real.pi),
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) j).smulRight
            ((((α j + 1 : ℕ) : ℂ) *
              (∏ k : Fin d, (circleMap (c k) R (θ k) - u k)⁻¹ ^
                ((α + Pi.single (M := fun _ => ℕ) j 1) k + 1))) • v θ) := by
      refine integral_finsetSum Finset.univ fun j _ => ?_
      refine ContinuousLinearMap.integrable_comp
        (ContinuousLinearMap.smulRightL ℂ (Fin d → ℂ) E
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) j)) ?_
      have hint := (ret_cauchyInt_integrable hv hR hu (α + Pi.single (M := fun _ => ℕ) j 1)).smul
        ((α j + 1 : ℕ) : ℂ)
      refine hint.congr (Filter.Eventually.of_forall fun θ => ?_)
      simp [smul_smul]
    rw [h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    let L : E →L[ℂ] ((Fin d → ℂ) →L[ℂ] E) :=
      ContinuousLinearMap.smulRightL ℂ (Fin d → ℂ) E
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) j)
    have hL : ∫ θ in Icc (0 : Fin d → ℝ) (fun _ => 2 * Real.pi),
          L ((((α j + 1 : ℕ) : ℂ) *
            (∏ k : Fin d, (circleMap (c k) R (θ k) - u k)⁻¹ ^
              ((α + Pi.single (M := fun _ => ℕ) j 1) k + 1))) • v θ) =
        L (((α j + 1 : ℕ) : ℂ) • ret_cauchyInt v c R (α + Pi.single (M := fun _ => ℕ) j 1) u) := by
      rw [L.integral_comp_comm]
      · unfold ret_cauchyInt
        rw [← integral_smul]
        congr 2
        ext θ
        simp [smul_smul]
      · have hint := (ret_cauchyInt_integrable hv hR hu (α + Pi.single (M := fun _ => ℕ) j 1)).smul
          ((α j + 1 : ℕ) : ℂ)
        refine hint.congr (Filter.Eventually.of_forall fun θ => ?_)
        simp [smul_smul]
    exact hL
  exact hfderiv.congr_fderiv hsum_int

lemma ret_contDiffOn_cauchyInt : ∀ (m : ℕ) {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {v : (Fin d → ℝ) → E}
    (_hv : ContinuousOn v (Icc (0 : Fin d → ℝ) (fun _ => 2 * Real.pi)))
    {c : Fin d → ℂ} {R : ℝ} (_hR : 0 < R) (α : Fin d → ℕ),
    ContDiffOn ℂ m (ret_cauchyInt v c R α) (Metric.ball c (R / 2))
  | 0, d, E, _, _, _, v, hv, c, R, hR, α => by
    simp only [Nat.cast_zero, contDiffOn_zero]
    intro u hu
    exact (ret_hasFDerivAt_cauchyInt hv hR hu α).continuousAt.continuousWithinAt
  | m + 1, d, E, _, _, _, v, hv, c, R, hR, α => by
    have hdiff : DifferentiableOn ℂ (ret_cauchyInt v c R α) (Metric.ball c (R / 2)) :=
      fun u hu => (ret_hasFDerivAt_cauchyInt hv hR hu α).differentiableAt.differentiableWithinAt
    push_cast
    refine contDiffOn_succ_of_fderiv_apply hdiff (fun h => by simp at h) fun w => ?_
    have heq : EqOn (fun u => fderivWithin ℂ (ret_cauchyInt v c R α) (Metric.ball c (R / 2)) u w)
        (fun u => ∑ j : Fin d, (w j * ((α j + 1 : ℕ) : ℂ)) •
          ret_cauchyInt v c R (α + Pi.single (M := fun _ => ℕ) j 1) u)
        (Metric.ball c (R / 2)) := by
      intro u hu
      dsimp only
      rw [fderivWithin_of_isOpen Metric.isOpen_ball hu]
      rw [(ret_hasFDerivAt_cauchyInt hv hR hu α).fderiv]
      simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.proj_apply, smul_smul]
    refine ContDiffOn.congr ?_ heq
    refine ContDiffOn.sum fun j _ => ?_
    exact contDiffOn_const.smul (ret_contDiffOn_cauchyInt m hv hR (α + Pi.single (M := fun _ => ℕ) j 1))

lemma ret_differentiableOn_contDiffAt_real {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {U : Set (Fin d → ℂ)} (hU : IsOpen U)
    {g : (Fin d → ℂ) → E} (hg : DifferentiableOn ℂ g U) {u₀ : Fin d → ℂ} (hu₀ : u₀ ∈ U) :
    ContDiffAt ℝ ∞ g u₀ := by
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 hU u₀ hu₀
  have hcb : Metric.closedBall u₀ (R / 2) ⊆ U :=
    Metric.closedBall_subset_ball (half_lt_self hR) |>.trans hball
  let R' := R / 2
  have hR' : 0 < R' := half_pos hR
  let v : (Fin d → ℝ) → E := fun θ =>
    (2 * Real.pi * Complex.I : ℂ) ^ (- (d : ℤ)) •
      ((∏ j : Fin d, (R' : ℂ) * Complex.exp (θ j * Complex.I) * Complex.I) •
        g (torusMap u₀ (fun _ => R') θ))
  have hv_cont : ContinuousOn v (Icc (0 : Fin d → ℝ) (fun _ => 2 * Real.pi)) := by
    have hcont_t : Continuous (torusMap u₀ (fun _ => R')) := by
      refine continuous_pi fun j => ?_
      exact (continuous_circleMap (u₀ j) R').comp (continuous_apply j)
    have hmap : MapsTo (torusMap u₀ (fun _ => R')) (Icc (0 : Fin d → ℝ) (fun _ => 2 * Real.pi))
        (Metric.closedBall u₀ R') := by
      intro θ _
      rw [Metric.mem_closedBall, dist_pi_le_iff hR'.le]
      intro j
      exact Metric.sphere_subset_closedBall (circleMap_mem_sphere (u₀ j) hR'.le (θ j))
    refine ContinuousOn.smul continuousOn_const (ContinuousOn.smul ?_ ?_)
    · fun_prop
    · exact (hg.continuousOn.mono hcb).comp hcont_t.continuousOn hmap
  have heq : EqOn g (ret_cauchyInt v u₀ R' 0) (Metric.ball u₀ (R' / 2)) := by
    intro u hu
    have hu' : u ∈ Metric.ball u₀ R' :=
      Metric.ball_subset_ball (half_le_self hR'.le) hu
    have hcf := ret_cauchyFormula d hR' (hg.mono hcb) hu'
    have hc : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    calc
      g u = (2 * Real.pi * Complex.I : ℂ) ^ (-(d : ℤ)) •
          ((2 * Real.pi * Complex.I : ℂ) ^ d • g u) := by
          rw [smul_smul, ← zpow_natCast, ← zpow_add₀ hc, neg_add_cancel, zpow_zero, one_smul]
      _ = (2 * Real.pi * Complex.I : ℂ) ^ (-(d : ℤ)) •
          (∯ ζ in T(u₀, fun _ => R'), (∏ j : Fin d, (ζ j - u j)⁻¹) • g ζ) := by
          rw [hcf]
      _ = ret_cauchyInt v u₀ R' 0 u := by
          simp only [ret_cauchyInt, torusIntegral, v, Pi.zero_apply, zero_add, pow_one,
            ← integral_smul]
          refine setIntegral_congr_fun measurableSet_Icc fun θ _ => ?_
          simp only [torusMap, circleMap, smul_smul]
          congr 1
          ring_nf
  have hcd_nat : ∀ m : ℕ, ContDiffOn ℂ m g (Metric.ball u₀ (R' / 2)) := by
    intro m
    exact (ret_contDiffOn_cauchyInt m hv_cont hR' 0).congr heq
  have hcd_inf : ContDiffOn ℂ ∞ g (Metric.ball u₀ (R' / 2)) :=
    contDiffOn_infty.2 hcd_nat
  exact (hcd_inf.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (half_pos hR')))).restrict_scalars ℝ

/-! ### Part 3: Local normal-equation IFT -/

lemma ret_contDiffOn_holProjPt {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
    {g : HChartSpace d → (Fin (n + 1) → ℂ)} (hg : HolLiftInto X U g) :
    ContDiffOn ℝ ∞ (fun u => projPt (g u)) U := by
  intro u₀ hu₀
  have hcd_g : ∀ u ∈ U, ContDiffAt ℝ ∞ g u :=
    fun u hu => ret_differentiableOn_contDiffAt_real hg.1 hg.2.1 hu
  have hden_ne : ∀ u ∈ U, (∑ j : Fin (n + 1), g u j * star (g u j)) ≠ 0 := by
    intro u hu
    have h1 : (∑ j : Fin (n + 1), g u j * star (g u j)) =
        ((∑ j, Complex.normSq (g u j) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ => Complex.mul_conj (g u j)
    rw [h1]
    have hne : g u ≠ 0 := (hg.2.2 u hu).1
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
    have hpos : 0 < ∑ k : Fin (n + 1), Complex.normSq (g u k) :=
      lt_of_lt_of_le (Complex.normSq_pos.2 hj)
        (Finset.single_le_sum (fun k _ => Complex.normSq_nonneg (g u k)) (Finset.mem_univ j))
    exact Complex.ofReal_ne_zero.2 hpos.ne'
  have hcd_at : ContDiffAt ℝ ∞ (fun u => projPt (g u)) u₀ := by
    refine contDiffAt_pi.2 fun ij => ?_
    have hnum : ContDiffAt ℝ ∞ (fun u => g u ij.1 * star (g u ij.2)) u₀ := by
      have h1 : ContDiffAt ℝ ∞ (fun u => g u ij.1) u₀ :=
        (contDiffAt_pi.1 (hcd_g u₀ hu₀)) ij.1
      have h2 : ContDiffAt ℝ ∞ (fun u => star (g u ij.2)) u₀ :=
        (Complex.conjCLE.contDiff.contDiffAt).comp u₀ ((contDiffAt_pi.1 (hcd_g u₀ hu₀)) ij.2)
      exact h1.mul h2
    have hden : ContDiffAt ℝ ∞ (fun u => ∑ j : Fin (n + 1), g u j * star (g u j)) u₀ := by
      refine ContDiffAt.sum fun j _ => ?_
      have h1 : ContDiffAt ℝ ∞ (fun u => g u j) u₀ :=
        (contDiffAt_pi.1 (hcd_g u₀ hu₀)) j
      have h2 : ContDiffAt ℝ ∞ (fun u => star (g u j)) u₀ :=
        (Complex.conjCLE.contDiff.contDiffAt).comp u₀ ((contDiffAt_pi.1 (hcd_g u₀ hu₀)) j)
      exact h1.mul h2
    have hinv : ContDiffAt ℝ ∞ (fun u => (∑ j : Fin (n + 1), g u j * star (g u j))⁻¹) u₀ :=
      ((contDiffAt_inv (𝕜 := ℂ) (hden_ne u₀ hu₀)).restrict_scalars ℝ).comp u₀ hden
    simpa only [projPt, div_eq_mul_inv] using hnum.mul hinv
  exact hcd_at.contDiffWithinAt

noncomputable def ret_normalEq {n d : ℕ} (f : HChartSpace d → HSpace n)
    (yu : HSpace n × HChartSpace d) : HChartSpace d :=
  fun k =>
    Complex.ofReal (ret_frobInner (yu.1 - f yu.2) (fderiv ℝ f yu.2 (Pi.single k 1))) +
    Complex.I * Complex.ofReal
      (ret_frobInner (yu.1 - f yu.2) (fderiv ℝ f yu.2 (Pi.single k Complex.I)))

lemma ret_contDiffOn_normalEq {n d : ℕ} {f : HChartSpace d → HSpace n} {U : Set (HChartSpace d)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (ret_normalEq f) (Set.univ ×ˢ U) := by
  have hfderiv : ContDiffOn ℝ ∞ (fderivWithin ℝ f U) U :=
    hf.fderivWithin hU.uniqueDiffOn (by simp)
  have hfderiv_eq : EqOn (fderiv ℝ f) (fderivWithin ℝ f U) U := fun u hu =>
    (fderivWithin_of_isOpen hU hu).symm
  have hfderiv' : ContDiffOn ℝ ∞ (fderiv ℝ f) U := hfderiv.congr hfderiv_eq
  have h1 : ContDiffOn ℝ ∞ (fun yu : HSpace n × HChartSpace d => yu.1 - f yu.2) (Set.univ ×ˢ U) :=
    contDiffOn_fst.sub (hf.comp contDiffOn_snd fun _ h => h.2)
  refine contDiffOn_pi.2 fun k => ?_
  have h2a : ContDiffOn ℝ ∞
      (fun yu : HSpace n × HChartSpace d => fderiv ℝ f yu.2 (Pi.single k 1)) (Set.univ ×ˢ U) :=
    (hfderiv'.comp contDiffOn_snd fun _ h => h.2).clm_apply contDiffOn_const
  have h2b : ContDiffOn ℝ ∞
      (fun yu : HSpace n × HChartSpace d => fderiv ℝ f yu.2 (Pi.single k Complex.I))
      (Set.univ ×ˢ U) :=
    (hfderiv'.comp contDiffOn_snd fun _ h => h.2).clm_apply contDiffOn_const
  have ha : ContDiffOn ℝ ∞
      (fun yu : HSpace n × HChartSpace d =>
        Complex.ofRealCLM (ret_frobInner (yu.1 - f yu.2) (fderiv ℝ f yu.2 (Pi.single k 1))))
      (Set.univ ×ˢ U) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (ret_contDiff_frobInner h1 h2a)
  have hb : ContDiffOn ℝ ∞
      (fun yu : HSpace n × HChartSpace d =>
        Complex.I * Complex.ofRealCLM
          (ret_frobInner (yu.1 - f yu.2) (fderiv ℝ f yu.2 (Pi.single k Complex.I))))
      (Set.univ ×ˢ U) :=
    contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn (ret_contDiff_frobInner h1 h2b))
  exact ha.add hb

lemma ret_isInvertible_normalEq_inr {n d : ℕ} {f : HChartSpace d → HSpace n} {U : Set (HChartSpace d)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) {u₀ : HChartSpace d} (hu₀ : u₀ ∈ U)
    (hinj : Function.Injective (fderiv ℝ f u₀)) :
    (fderiv ℝ (ret_normalEq f) (f u₀, u₀) ∘L
      ContinuousLinearMap.inr ℝ (HSpace n) (HChartSpace d)).IsInvertible := by
  have hcd_prod : ContDiffAt ℝ ∞ (ret_normalEq f) (f u₀, u₀) :=
    (ret_contDiffOn_normalEq hU hf).contDiffAt ((isOpen_univ.prod hU).mem_nhds ⟨trivial, hu₀⟩)
  have hdiff_prod : DifferentiableAt ℝ (ret_normalEq f) (f u₀, u₀) :=
    hcd_prod.differentiableAt (by simp)
  have hL : HasFDerivAt (fun u => ret_normalEq f (f u₀, u))
      (fderiv ℝ (ret_normalEq f) (f u₀, u₀) ∘L
        ContinuousLinearMap.inr ℝ (HSpace n) (HChartSpace d)) u₀ := by
    have hinr : HasFDerivAt (fun u => (f u₀, u))
        (ContinuousLinearMap.inr ℝ (HSpace n) (HChartSpace d)) u₀ :=
      (hasFDerivAt_const (f u₀) u₀).prodMk (hasFDerivAt_id u₀)
    exact hdiff_prod.hasFDerivAt.comp u₀ hinr
  let L := fderiv ℝ (ret_normalEq f) (f u₀, u₀) ∘L
    ContinuousLinearMap.inr ℝ (HSpace n) (HChartSpace d)
  have hfu : ContDiffAt ℝ ∞ f u₀ := hf.contDiffAt (hU.mem_nhds hu₀)
  have hdiff_f : DifferentiableAt ℝ f u₀ := hfu.differentiableAt (by simp)
  have hfd_f : ContDiffOn ℝ ∞ (fderiv ℝ f) U :=
    (hf.fderivWithin hU.uniqueDiffOn (by simp)).congr fun u hu => (fderivWithin_of_isOpen hU hu).symm
  have hdiff_df : DifferentiableAt ℝ (fderiv ℝ f) u₀ :=
    (hfd_f.contDiffAt (hU.mem_nhds hu₀)).differentiableAt (by simp)
  have hcomp : ∀ (k : Fin d) (e : ℂ),
      HasFDerivAt (fun u => ret_frobInner (f u₀ - f u) (fderiv ℝ f u (Pi.single k e)))
        (ContinuousLinearMap.mk
          ({ toFun := fun w : HChartSpace d =>
              - ret_frobInner (fderiv ℝ f u₀ w) (fderiv ℝ f u₀ (Pi.single k e))
             map_add' := fun w₁ w₂ => by
               rw [map_add, ret_frobInner_add_left]; ring
             map_smul' := fun (r : ℝ) w => by
               rw [map_smul, ret_frobInner_smul_left]; simp } : HChartSpace d →ₗ[ℝ] ℝ)
          (by
            have hcont : Continuous (fun w =>
                - ret_frobInner (fderiv ℝ f u₀ w) (fderiv ℝ f u₀ (Pi.single k e))) :=
              ((ret_isBoundedBilinearMap_frobInner n).continuous.comp
                ((fderiv ℝ f u₀).continuous.prodMk continuous_const)).neg
            exact hcont)) u₀ := by
    intro k e
    have ha : HasFDerivAt (fun u => f u₀ - f u) (- fderiv ℝ f u₀) u₀ :=
      ((hasFDerivAt_const (f u₀) u₀).sub hdiff_f.hasFDerivAt).congr_fderiv (by simp)
    have hb : HasFDerivAt (fun u => fderiv ℝ f u (Pi.single k e))
        ((fderiv ℝ (fderiv ℝ f) u₀).flip (Pi.single k e)) u₀ :=
      ((hdiff_df.hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single k e) u₀)).congr_fderiv (by simp))
    have hprod := ret_hasFDerivAt_frobInner ha hb
    refine hprod.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.prod_apply,
      neg_apply, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, sub_self]
    have hd := (ret_isBoundedBilinearMap_frobInner n).deriv_apply
      (0, fderiv ℝ f u₀ (Pi.single k e))
      (- fderiv ℝ f u₀ w, (fderiv ℝ (fderiv ℝ f) u₀).flip (Pi.single k e) w)
    rw [hd]
    simp [ret_frobInner_zero_left,
      show ret_frobInner (- fderiv ℝ f u₀ w) (fderiv ℝ f u₀ (Pi.single k e)) =
        - ret_frobInner (fderiv ℝ f u₀ w) (fderiv ℝ f u₀ (Pi.single k e)) by
        rw [← neg_one_smul ℝ, ret_frobInner_smul_left]; ring]
  have hLw : ∀ (w : HChartSpace d) (k : Fin d),
      (L w k).re = - ret_frobInner (fderiv ℝ f u₀ w) (fderiv ℝ f u₀ (Pi.single k 1)) ∧
      (L w k).im = - ret_frobInner (fderiv ℝ f u₀ w) (fderiv ℝ f u₀ (Pi.single k Complex.I)) := by
    intro w k
    have hk_deriv := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℂ) k).hasFDerivAt.comp u₀ hL
    have h1 := Complex.ofRealCLM.hasFDerivAt.comp u₀ (hcomp k 1)
    have h2 := (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℂ) Complex.I).hasFDerivAt.comp
      u₀ (Complex.ofRealCLM.hasFDerivAt.comp u₀ (hcomp k Complex.I))
    have hsum := h1.add h2
    have hsum' : HasFDerivAt
        (⇑(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℂ) k) ∘
          fun u => ret_normalEq f (f u₀, u)) _ u₀ :=
      hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => by
        simp only [Function.comp_apply, ContinuousLinearMap.proj_apply, Pi.add_apply,
          ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
          Complex.ofRealCLM_apply, smul_eq_mul, ret_normalEq]
        ring)
    have hfd_eq := hk_deriv.unique hsum'
    have hw_eq := congrArg (fun T : HChartSpace d →L[ℝ] ℂ => T w) hfd_eq
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.proj_apply,
      add_apply, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      Complex.ofRealCLM_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul] at hw_eq
    constructor
    · have := congrArg Complex.re hw_eq
      simpa [L] using this
    · have := congrArg Complex.im hw_eq
      simpa [L] using this
  have hinj_L : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have hw_exp : w = ∑ k : Fin d, ((w k).re • Pi.single (M := fun _ => ℂ) k (1 : ℂ) +
        (w k).im • Pi.single (M := fun _ => ℂ) k Complex.I) := by
      ext j
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Complex.real_smul]
      rw [Finset.sum_eq_single j]
      · simp [Complex.re_add_im]
      · intro k _ hkj
        simp [Pi.single_eq_of_ne hkj.symm]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hDf_exp : fderiv ℝ f u₀ w =
        ∑ k : Fin d, ((w k).re • fderiv ℝ f u₀ (Pi.single k 1) +
          (w k).im • fderiv ℝ f u₀ (Pi.single k Complex.I)) := by
      conv_lhs => rw [hw_exp]
      simp only [map_sum, map_add, map_smul]
    have hsq0 : ret_frobSq (fderiv ℝ f u₀ w) = 0 := by
      unfold ret_frobSq
      conv_lhs => rhs; rw [hDf_exp]
      have hsum_inner : ∀ (s : Finset (Fin d)) (g : Fin d → HSpace n),
          ret_frobInner (fderiv ℝ f u₀ w) (∑ k ∈ s, g k) =
            ∑ k ∈ s, ret_frobInner (fderiv ℝ f u₀ w) (g k) := by
        intro s g
        induction s using Finset.induction_on with
        | empty => simp [ret_frobInner_zero_right]
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, ret_frobInner_add_right, ih, Finset.sum_insert ha]
      rw [hsum_inner]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [ret_frobInner_add_right, ret_frobInner_smul_right, ret_frobInner_smul_right]
      have hre := (hLw w k).1
      have him := (hLw w k).2
      rw [hw] at hre him
      simp only [Pi.zero_apply, Complex.zero_re, Complex.zero_im] at hre him
      have h1 : ret_frobInner (fderiv ℝ f u₀ w) (fderiv ℝ f u₀ (Pi.single k 1)) = 0 := by linarith
      have h2 : ret_frobInner (fderiv ℝ f u₀ w) (fderiv ℝ f u₀ (Pi.single k Complex.I)) = 0 := by linarith
      rw [h1, h2]
      ring
    have hDf0 : fderiv ℝ f u₀ w = 0 := (ret_frobSq_eq_zero _).1 hsq0
    exact hinj (hDf0.trans (map_zero _).symm)
  have hbij_L : Function.Bijective L :=
    ⟨hinj_L, (LinearMap.injective_iff_surjective.1 hinj_L)⟩
  let e : HChartSpace d ≃ₗ[ℝ] HChartSpace d := LinearEquiv.ofBijective L hbij_L
  exact ⟨e.toContinuousLinearEquiv, rfl⟩

lemma ret_isOpen_isInvertible {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] :
    IsOpen {T : E →L[ℝ] E | T.IsInvertible} := by
  have heq : {T : E →L[ℝ] E | T.IsInvertible} = {T : E →L[ℝ] E | IsUnit T} := by
    ext T
    constructor
    · rintro ⟨e, rfl⟩
      exact ⟨⟨(e : E →L[ℝ] E), (e.symm : E →L[ℝ] E),
        by ext x; simp, by ext x; simp⟩, rfl⟩
    · rintro ⟨u, rfl⟩
      exact ContinuousLinearMap.IsInvertible.of_inverse u.val_inv u.inv_val
  rw [heq]
  exact Units.isOpen

lemma ret_normalEq_of_isMinOn {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
    (hU : IsOpen U) {f : HChartSpace d → HSpace n} (hf_cont : ContDiffOn ℝ ∞ f U)
    (hf_mem : ∀ u ∈ U, f u ∈ X) {y : HSpace n} {u : HChartSpace d} (hu : u ∈ U)
    (hmin : IsMinOn (fun x => ret_frobSq (y - x)) X (f u)) :
    ret_normalEq f (y, u) = 0 := by
  let φ : HChartSpace d → ℝ := fun u' => ret_frobSq (y - f u')
  have hloc : IsLocalMin φ u := by
    refine Filter.eventually_of_mem (hU.mem_nhds hu) fun u' hu' => ?_
    exact hmin (hf_mem u' hu')
  have hfd0 : fderiv ℝ φ u = 0 := hloc.fderiv_eq_zero
  have hdiff_f : DifferentiableAt ℝ f u := (hf_cont.contDiffAt (hU.mem_nhds hu)).differentiableAt (by simp)
  have ha : HasFDerivAt (fun u' => y - f u') (- fderiv ℝ f u) u :=
    ((hasFDerivAt_const y u).sub hdiff_f.hasFDerivAt).congr_fderiv (by simp)
  have hφ_deriv : HasFDerivAt φ
      ((ret_isBoundedBilinearMap_frobInner n).deriv (y - f u, y - f u) ∘L (- fderiv ℝ f u).prod (- fderiv ℝ f u))
      u :=
    ret_hasFDerivAt_frobInner ha ha
  have hfd_eq := hφ_deriv.fderiv
  rw [hfd0] at hfd_eq
  have hinner0 : ∀ v : HChartSpace d, ret_frobInner (y - f u) (fderiv ℝ f u v) = 0 := by
    intro v
    have hv := congrArg (fun T : HChartSpace d →L[ℝ] ℝ => T v) hfd_eq
    simp only [zero_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.prod_apply, neg_apply] at hv
    rw [(ret_isBoundedBilinearMap_frobInner n).deriv_apply] at hv
    have hsym : ret_frobInner (- fderiv ℝ f u v) (y - f u) =
        - ret_frobInner (y - f u) (fderiv ℝ f u v) := by
      rw [ret_frobInner_symm, ← neg_one_smul ℝ, ret_frobInner_smul_right]; ring
    have hsym2 : ret_frobInner (y - f u) (- fderiv ℝ f u v) =
        - ret_frobInner (y - f u) (fderiv ℝ f u v) := by
      rw [← neg_one_smul ℝ, ret_frobInner_smul_right]; ring
    linarith
  ext k
  simp [ret_normalEq, hinner0 (Pi.single k 1), hinner0 (Pi.single k Complex.I)]

lemma ret_local_chart_retraction {n d : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X)
    {x₀ : HSpace n} (hx₀ : x₀ ∈ X) :
    ∃ (δ : ℝ) (U W : Set (HChartSpace d)) (f : HChartSpace d → HSpace n)
      (ψ : HSpace n → HChartSpace d),
      0 < δ ∧ IsOpen U ∧ IsOpen W ∧ W ⊆ U ∧
      ContDiffOn ℝ ∞ f U ∧ (∀ u ∈ U, f u ∈ X) ∧
      (∀ y : HSpace n, ret_frobDist y x₀ < 2 * δ → ContDiffAt ℝ ∞ ψ y) ∧
      (∀ y : HSpace n, ret_frobDist y x₀ < 2 * δ → ψ y ∈ W) ∧
      (∀ y : HSpace n, ret_frobDist y x₀ < 2 * δ → ∀ u ∈ W, ret_normalEq f (y, u) = 0 ↔ u = ψ y) ∧
      (∀ x ∈ X, ret_frobDist x x₀ < 3 * δ → ∃ u ∈ W, f u = x) := by
  obtain ⟨U, V, g, h, hhol, hV_open, hx₀V, himg, hh_cont, hh_left, hinj⟩ := hX.2.2 x₀ hx₀
  let f : HChartSpace d → HSpace n := fun u => projPt (g u)
  have hf_cd : ContDiffOn ℝ ∞ f U := ret_contDiffOn_holProjPt hhol
  have hf_mem : ∀ u ∈ U, f u ∈ X := fun u hu => (hhol.2.2 u hu).2
  have hx₀_img : x₀ ∈ f '' U := by
    rw [himg]
    exact ⟨hx₀, hx₀V⟩
  obtain ⟨u₀, hu₀U, hfu₀⟩ := hx₀_img
  have hnorm_cd : ContDiffOn ℝ ∞ (ret_normalEq f) (Set.univ ×ˢ U) :=
    ret_contDiffOn_normalEq hhol.1 hf_cd
  have hnorm_at : ContDiffAt ℝ ∞ (ret_normalEq f) (x₀, u₀) := by
    rw [← hfu₀]
    exact hnorm_cd.contDiffAt ((isOpen_univ.prod hhol.1).mem_nhds ⟨trivial, hu₀U⟩)
  have hL_inv : (fderiv ℝ (ret_normalEq f) (x₀, u₀) ∘L
      ContinuousLinearMap.inr ℝ (HSpace n) (HChartSpace d)).IsInvertible := by
    rw [← hfu₀]
    exact ret_isInvertible_normalEq_inr hhol.1 hf_cd hu₀U (hinj u₀ hu₀U)
  let ψ := hnorm_at.implicitFunction (by simp) hL_inv
  have hψ_self : ψ x₀ = u₀ := hnorm_at.implicitFunction_apply_self (by simp) hL_inv
  have hψ_at : ContDiffAt ℝ ∞ ψ x₀ := hnorm_at.contDiffAt_implicitFunction (by simp) hL_inv
  have hψ_cont : ContinuousAt ψ x₀ := (hψ_at.differentiableAt (by simp)).continuousAt
  have hnorm_x₀ : ret_normalEq f (x₀, u₀) = 0 := by
    ext k
    simp [ret_normalEq, hfu₀, ret_frobInner_zero_left]
  have hev_iff : ∀ᶠ yu in 𝓝 (x₀, u₀), ret_normalEq f yu = 0 ↔ ψ yu.1 = yu.2 := by
    have h := hnorm_at.eventually_apply_eq_iff_implicitFunction (by simp) hL_inv
    simpa only [hnorm_x₀] using h
  have hinv_open : IsOpen {yu : HSpace n × HChartSpace d |
      yu.2 ∈ U ∧ (fderiv ℝ (ret_normalEq f) yu ∘L
        ContinuousLinearMap.inr ℝ (HSpace n) (HChartSpace d)).IsInvertible} := by
    have hcont_fd : ContinuousOn (fun yu : HSpace n × HChartSpace d =>
        fderiv ℝ (ret_normalEq f) yu ∘L ContinuousLinearMap.inr ℝ (HSpace n) (HChartSpace d))
        (Set.univ ×ˢ U) := by
      have hfd1 : ContDiffOn ℝ 1 (fderiv ℝ (ret_normalEq f)) (Set.univ ×ˢ U) := by
        have hcd2 : ContDiffOn ℝ 2 (ret_normalEq f) (Set.univ ×ˢ U) :=
          hnorm_cd.of_le (WithTop.coe_le_coe.2 le_top)
        exact (hcd2.fderivWithin (isOpen_univ.prod hhol.1).uniqueDiffOn le_rfl).congr
          fun yu hyu => (fderivWithin_of_isOpen (isOpen_univ.prod hhol.1) hyu).symm
      exact ((ContinuousLinearMap.compL ℝ (HChartSpace d) (HSpace n × HChartSpace d)
        (HChartSpace d)).flip (ContinuousLinearMap.inr ℝ (HSpace n) (HChartSpace d))).continuous.comp_continuousOn
        hfd1.continuousOn
    have hEq : {yu : HSpace n × HChartSpace d | yu.2 ∈ U ∧
        (fderiv ℝ (ret_normalEq f) yu ∘L
          ContinuousLinearMap.inr ℝ (HSpace n) (HChartSpace d)).IsInvertible} =
        (Set.univ ×ˢ U) ∩ (fun yu : HSpace n × HChartSpace d =>
          fderiv ℝ (ret_normalEq f) yu ∘L ContinuousLinearMap.inr ℝ (HSpace n) (HChartSpace d)) ⁻¹'
          {T : HChartSpace d →L[ℝ] HChartSpace d | T.IsInvertible} := by
      ext yu; simp
    rw [hEq]
    exact hcont_fd.isOpen_inter_preimage (isOpen_univ.prod hhol.1) ret_isOpen_isInvertible
  have hprod_nhds : {yu : HSpace n × HChartSpace d |
      (yu.2 ∈ U ∧ (fderiv ℝ (ret_normalEq f) yu ∘L
        ContinuousLinearMap.inr ℝ (HSpace n) (HChartSpace d)).IsInvertible) ∧
      (ret_normalEq f yu = 0 ↔ ψ yu.1 = yu.2)} ∈ 𝓝 (x₀, u₀) :=
    Filter.inter_mem (hinv_open.mem_nhds ⟨hu₀U, hL_inv⟩) hev_iff
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hprod_nhds
  obtain ⟨B₀, hB₀_nhds, W₀, hW₀_nhds, hBW_sub⟩ := hprod_nhds
  obtain ⟨W, hW_sub, hW_open, hu₀W⟩ := mem_nhds_iff.1 hW₀_nhds
  have hW_sub_U : W ⊆ U := fun u hu => (hBW_sub (mk_mem_prod (mem_of_mem_nhds hB₀_nhds) (hW_sub hu))).1.1
  have hψ_cont_on : ∃ B₁ ∈ 𝓝 x₀, ∀ y ∈ B₁, ContinuousAt ψ y := by
    have h1 : ContDiffAt ℝ 1 ψ x₀ := hψ_at.of_le (WithTop.coe_le_coe.2 le_top)
    have hev1 : ∀ᶠ y in 𝓝 x₀, ContDiffAt ℝ 1 ψ y := h1.eventually (by simp)
    exact ⟨{y | ContDiffAt ℝ 1 ψ y}, hev1, fun y (hy : ContDiffAt ℝ 1 ψ y) =>
      (hy.differentiableAt one_ne_zero).continuousAt⟩
  obtain ⟨B₁, hB₁_nhds, hB₁_cont⟩ := hψ_cont_on
  have hψ_into : ψ ⁻¹' W ∈ 𝓝 x₀ := hψ_cont.preimage_mem_nhds (hW_open.mem_nhds (hψ_self ▸ hu₀W))
  have hh_ball : ∃ r₁ > 0, Metric.ball x₀ r₁ ⊆ V ∧ ∀ x ∈ X ∩ Metric.ball x₀ r₁, h x ∈ W := by
    have hhc := hh_cont x₀ ⟨hx₀, hx₀V⟩
    have hhx₀ : h x₀ = u₀ := by rw [← hfu₀]; exact hh_left u₀ hu₀U
    have hpre : h ⁻¹' W ∈ 𝓝[X ∩ V] x₀ :=
      hhc.preimage_mem_nhdsWithin (hW_open.mem_nhds (hhx₀ ▸ hu₀W))
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hpre
    obtain ⟨s, hs_nhds, hs_sub⟩ := hpre
    obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hs_nhds (hV_open.mem_nhds hx₀V))
    refine ⟨r₁, hr₁, fun x hx => (hr₁_sub hx).2, fun x hx => ?_⟩
    exact hs_sub ⟨(hr₁_sub hx.2).1, ⟨hx.1, (hr₁_sub hx.2).2⟩⟩
  obtain ⟨r₁, hr₁, hr₁_V, hr₁_W⟩ := hh_ball
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.mem_nhds_iff.1
    (Filter.inter_mem hB₀_nhds (Filter.inter_mem hB₁_nhds hψ_into))
  let δ := min (r₀ / 2) (r₁ / 3)
  have hδ : 0 < δ := lt_min (half_pos hr₀) (by positivity)
  have hB_mem : ∀ y, ret_frobDist y x₀ < 2 * δ → y ∈ Metric.ball x₀ r₀ := by
    intro y hy
    rw [Metric.mem_ball, dist_eq_norm]
    calc
      ‖y - x₀‖ ≤ ret_frobDist y x₀ := ret_norm_sub_le_frobDist y x₀
      _ < 2 * δ := hy
      _ ≤ 2 * (r₀ / 2) := mul_le_mul_of_nonneg_left (min_le_left _ _) zero_le_two
      _ = r₀ := by ring
  refine ⟨δ, U, W, f, ψ, hδ, hhol.1, hW_open, hW_sub_U, hf_cd, hf_mem, ?_, ?_, ?_, ?_⟩
  · intro y hy
    have hyB : y ∈ B₀ ∧ y ∈ B₁ ∧ ψ y ∈ W := hr₀_sub (hB_mem y hy)
    have hy_cd : ContDiffAt ℝ ∞ (ret_normalEq f) (y, ψ y) :=
      hnorm_cd.contDiffAt ((isOpen_univ.prod hhol.1).mem_nhds ⟨trivial, hW_sub_U hyB.2.2⟩)
    have hy_inv : (fderiv ℝ (ret_normalEq f) (y, ψ y) ∘L
        ContinuousLinearMap.inr ℝ (HSpace n) (HChartSpace d)).IsInvertible :=
      (hBW_sub (mk_mem_prod hyB.1 (hW_sub hyB.2.2))).1.2
    have hy_eq0 : ret_normalEq f (y, ψ y) = 0 :=
      (hBW_sub (mk_mem_prod hyB.1 (hW_sub hyB.2.2))).2.2 rfl
    let ψy := hy_cd.implicitFunction (by simp) hy_inv
    have hψy_cd : ContDiffAt ℝ ∞ ψy y := hy_cd.contDiffAt_implicitFunction (by simp) hy_inv
    have hev_y : ∀ᶠ y' in 𝓝 y, ψy y' = ψ y' := by
      have h1 : ∀ᶠ y' in 𝓝 y, y' ∈ B₀ :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (hB_mem y hy)) fun y' hy' => (hr₀_sub hy').1
      have h2 : ∀ᶠ y' in 𝓝 y, ψ y' ∈ W :=
        (hB₁_cont y hyB.2.1).preimage_mem_nhds (hW_open.mem_nhds hyB.2.2)
      have h3 : ∀ᶠ yu in 𝓝 (y, ψ y), ret_normalEq f yu = 0 ↔ ψy yu.1 = yu.2 := by
        have h := hy_cd.eventually_apply_eq_iff_implicitFunction (by simp) hy_inv
        simpa only [hy_eq0] using h
      have h3' : ∀ᶠ y' in 𝓝 y, ret_normalEq f (y', ψ y') = 0 ↔ ψy y' = ψ y' :=
        (continuousAt_id.prodMk (hB₁_cont y hyB.2.1)).eventually h3
      filter_upwards [h1, h2, h3'] with y' hy'1 hy'2 hy'3
      have h0 : ret_normalEq f (y', ψ y') = 0 :=
        (hBW_sub (mk_mem_prod hy'1 (hW_sub hy'2))).2.2 rfl
      exact hy'3.1 h0
    exact hψy_cd.congr_of_eventuallyEq (hev_y.mono fun _ h => h.symm)
  · intro y hy
    exact (hr₀_sub (hB_mem y hy)).2.2
  · intro y hy u hu
    have hyB : y ∈ B₀ := (hr₀_sub (hB_mem y hy)).1
    have hiff := (hBW_sub (mk_mem_prod hyB (hW_sub hu))).2
    exact hiff.trans eq_comm
  · intro x hxX hx
    have hx_ball : x ∈ Metric.ball x₀ r₁ := by
      rw [Metric.mem_ball, dist_eq_norm]
      calc
        ‖x - x₀‖ ≤ ret_frobDist x x₀ := ret_norm_sub_le_frobDist x x₀
        _ < 3 * δ := hx
        _ ≤ 3 * (r₁ / 3) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
        _ = r₁ := by ring
    have hxV : x ∈ X ∩ V := ⟨hxX, hr₁_V hx_ball⟩
    rw [← himg] at hxV
    obtain ⟨u, huU, hfu⟩ := hxV
    refine ⟨u, ?_, hfu⟩
    have hu_eq : u = h x := by rw [← hfu]; exact (hh_left u huU).symm
    rw [hu_eq]
    exact hr₁_W x ⟨hxX, hx_ball⟩

/-! ### Part 4 & Part 5: Tubular neighborhood retraction and global smooth cutoff -/

lemma ret_exists_isMinOn {n : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X) (y : HSpace n) :
    ∃ x ∈ X, IsMinOn (fun x' => ret_frobSq (y - x')) X x := by
  have hcomp : IsCompact X := ret_isCompact_of_projAlg hX.1
  have hne : X.Nonempty := hX.2.1.nonempty
  have hcont : Continuous (fun x' : HSpace n => ret_frobSq (y - x')) := by
    have h1 : Continuous (fun x' : HSpace n => (y - x', y - x')) :=
      (continuous_const.sub continuous_id).prodMk (continuous_const.sub continuous_id)
    exact (ret_isBoundedBilinearMap_frobInner n).continuous.comp h1
  exact hcomp.exists_isMinOn hne hcont.continuousOn

theorem exists_smooth_retraction {n d : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X) :
    ∃ (r : HSpace n → HSpace n) (ε : ℝ),
      0 < ε ∧
      (∀ m : ℕ, ContDiff ℝ m r) ∧
      (∀ x ∈ X, r x = x) ∧
      (∀ x ∈ X, ∀ y : HSpace n, ‖y - x‖ < ε → r y ∈ X) := by
  classical
  have hX_comp : IsCompact X := ret_isCompact_of_projAlg hX.1
  have hX_ne : X.Nonempty := hX.2.1.nonempty
  choose δ U W f ψ hδ_pos hU_open hW_open hWU hf_cd hf_mem hψ_cd hψ_mem hψ_iff hf_surj using
    fun x₀ : X => ret_local_chart_retraction hX x₀.2
  let ballF : X → Set (HSpace n) := fun x₀ => {x | ret_frobDist x x₀.1 < δ x₀}
  have hballF_open : ∀ x₀ : X, IsOpen (ballF x₀) := fun x₀ =>
    isOpen_lt (ret_continuous_frobDist_left x₀.1) continuous_const
  have hcov : X ⊆ ⋃ x₀ : X, ballF x₀ := by
    intro x hx
    refine mem_iUnion.2 ⟨⟨x, hx⟩, ?_⟩
    simp [ballF, ret_frobDist_self, hδ_pos ⟨x, hx⟩]
  obtain ⟨S, hS_cov⟩ := hX_comp.elim_finite_subcover ballF hballF_open hcov
  have hS_ne : S.Nonempty := by
    obtain ⟨x, hx⟩ := hX_ne
    have hx' := hS_cov hx
    simp only [mem_iUnion, exists_prop] at hx'
    exact ⟨hx'.choose, hx'.choose_spec.1⟩
  let ε₀ : ℝ := S.inf' hS_ne δ
  have hε₀_pos : 0 < ε₀ := (Finset.lt_inf'_iff hS_ne).2 fun x₀ _ => hδ_pos x₀
  have hε₀_le : ∀ x₀ ∈ S, ε₀ ≤ δ x₀ := fun x₀ hx₀ => Finset.inf'_le δ hx₀
  let r₀ : HSpace n → HSpace n := fun y => Classical.choose (ret_exists_isMinOn hX y)
  have hr₀_mem : ∀ y, r₀ y ∈ X := fun y => (Classical.choose_spec (ret_exists_isMinOn hX y)).1
  have hr₀_min : ∀ y, IsMinOn (fun x' => ret_frobSq (y - x')) X (r₀ y) :=
    fun y => (Classical.choose_spec (ret_exists_isMinOn hX y)).2
  have hr₀_dist_min : ∀ y, ∀ x ∈ X, ret_frobDist y (r₀ y) ≤ ret_frobDist y x :=
    fun y x hx => Real.sqrt_le_sqrt (hr₀_min y hx)
  have hr₀_self : ∀ x ∈ X, r₀ x = x := by
    intro x hx
    have hle : ret_frobSq (x - r₀ x) ≤ ret_frobSq (x - x) := hr₀_min x hx
    rw [sub_self, show ret_frobSq 0 = 0 from by simp [ret_frobSq, ret_frobInner]] at hle
    have h0 : ret_frobSq (x - r₀ x) = 0 := le_antisymm hle (ret_frobSq_nonneg _)
    have hsub : x - r₀ x = 0 := (ret_frobSq_eq_zero _).1 h0
    exact (sub_eq_zero.1 hsub).symm
  let N : Set (HSpace n) := {y | ∃ x ∈ X, ret_frobDist y x < ε₀}
  have hN_open : IsOpen N := by
    have hEq : N = ⋃ x ∈ X, {y | ret_frobDist y x < ε₀} := by
      ext y; simp [N]
    rw [hEq]
    exact isOpen_biUnion fun x _ => isOpen_lt (ret_continuous_frobDist_left x) continuous_const
  have hr₀_cd : ∀ y ∈ N, ContDiffAt ℝ ∞ r₀ y := by
    intro y₀ hy₀
    obtain ⟨x, hxX, hy₀x⟩ := hy₀
    have hxS := hS_cov hxX
    simp only [mem_iUnion, exists_prop] at hxS
    obtain ⟨x₀, hx₀S, hxx₀⟩ := hxS
    let O : Set (HSpace n) := {y | ret_frobDist y x₀.1 < 2 * δ x₀} ∩ {y | ret_frobDist y x < ε₀}
    have hO_open : IsOpen O :=
      (isOpen_lt (ret_continuous_frobDist_left x₀.1) continuous_const).inter
        (isOpen_lt (ret_continuous_frobDist_left x) continuous_const)
    have hy₀O : y₀ ∈ O := by
      refine ⟨?_, hy₀x⟩
      calc
        ret_frobDist y₀ x₀.1 ≤ ret_frobDist y₀ x + ret_frobDist x x₀.1 :=
          ret_frobDist_triangle y₀ x x₀.1
        _ < ε₀ + δ x₀ := add_lt_add hy₀x hxx₀
        _ ≤ δ x₀ + δ x₀ := by gcongr; exact hε₀_le x₀ hx₀S
        _ = 2 * δ x₀ := by ring
    have hr₀_eq : EqOn r₀ (f x₀ ∘ ψ x₀) O := by
      intro y hyO
      have hy_dist_x₀ : ret_frobDist y x₀.1 < 2 * δ x₀ := hyO.1
      have hy_dist_x : ret_frobDist y x < ε₀ := hyO.2
      have hy_r₀_dist : ret_frobDist y (r₀ y) < ε₀ :=
        lt_of_le_of_lt (hr₀_dist_min y x hxX) hy_dist_x
      have hr₀_x₀ : ret_frobDist (r₀ y) x₀.1 < 3 * δ x₀ := by
        calc
          ret_frobDist (r₀ y) x₀.1 ≤ ret_frobDist (r₀ y) y + ret_frobDist y x₀.1 :=
            ret_frobDist_triangle (r₀ y) y x₀.1
          _ = ret_frobDist y (r₀ y) + ret_frobDist y x₀.1 := by rw [ret_frobDist_symm]
          _ < ε₀ + 2 * δ x₀ := add_lt_add hy_r₀_dist hy_dist_x₀
          _ ≤ δ x₀ + 2 * δ x₀ := by gcongr; exact hε₀_le x₀ hx₀S
          _ = 3 * δ x₀ := by ring
      obtain ⟨u, huW, hfu⟩ := hf_surj x₀ (r₀ y) (hr₀_mem y) hr₀_x₀
      have hmin_u : IsMinOn (fun x' => ret_frobSq (y - x')) X (f x₀ u) := by
        rw [hfu]; exact hr₀_min y
      have hnorm0 : ret_normalEq (f x₀) (y, u) = 0 :=
        ret_normalEq_of_isMinOn (hU_open x₀) (hf_cd x₀) (hf_mem x₀) (hWU x₀ huW) hmin_u
      have hu_eq : u = ψ x₀ y := (hψ_iff x₀ y hy_dist_x₀ u huW).1 hnorm0
      rw [← hfu, hu_eq]
      rfl
    have hcomp_at : ContDiffAt ℝ ∞ (f x₀ ∘ ψ x₀) y₀ := by
      have hf_at : ContDiffAt ℝ ∞ (f x₀) (ψ x₀ y₀) :=
        (hf_cd x₀).contDiffAt ((hU_open x₀).mem_nhds (hWU x₀ (hψ_mem x₀ y₀ hy₀O.1)))
      exact hf_at.comp y₀ (hψ_cd x₀ y₀ hy₀O.1)
    exact hcomp_at.congr_of_eventuallyEq (Filter.eventually_of_mem (hO_open.mem_nhds hy₀O) hr₀_eq)
  let distToX : HSpace n → ℝ := fun y => ret_frobDist y (r₀ y)
  have hdistToX_cont : Continuous distToX := by
    refine continuous_iff_continuousAt.2 fun y => ?_
    rw [Metric.continuousAt_iff]
    intro η hη
    refine ⟨η / ((n + 1 : ℕ) : ℝ), div_pos hη (by positivity), fun {y'} hy' => ?_⟩
    rw [Real.dist_eq, abs_sub_lt_iff]
    have h1 : distToX y' - distToX y ≤ ret_frobDist y' y := by
      have hle : distToX y' ≤ ret_frobDist y' (r₀ y) := hr₀_dist_min y' (r₀ y) (hr₀_mem y)
      linarith [ret_frobDist_triangle y' y (r₀ y)]
    have h2 : distToX y - distToX y' ≤ ret_frobDist y' y := by
      have hle : distToX y ≤ ret_frobDist y (r₀ y') := hr₀_dist_min y (r₀ y') (hr₀_mem y')
      linarith [ret_frobDist_triangle y y' (r₀ y'), ret_frobDist_symm y y']
    have h3 : ret_frobDist y' y < η := by
      calc
        ret_frobDist y' y ≤ ((n + 1 : ℕ) : ℝ) * ‖y' - y‖ := ret_frobDist_le_norm_sub y' y
        _ < ((n + 1 : ℕ) : ℝ) * (η / ((n + 1 : ℕ) : ℝ)) := by
            gcongr; simpa [dist_eq_norm] using hy'
        _ = η := by field_simp
    exact ⟨by linarith, by linarith⟩
  let K : Set (HSpace n) := {y | distToX y ≤ ε₀ / 2}
  let K' : Set (HSpace n) := {y | distToX y ≤ 3 * ε₀ / 4}
  let U_mid : Set (HSpace n) := {y | distToX y < 3 * ε₀ / 4}
  have hK_closed : IsClosed K := isClosed_le hdistToX_cont continuous_const
  have hK'_closed : IsClosed K' := isClosed_le hdistToX_cont continuous_const
  have hU_mid_open : IsOpen U_mid := isOpen_lt hdistToX_cont continuous_const
  have hK_sub_int : K ⊆ interior K' := by
    have hsub : U_mid ⊆ K' := fun y (hy : distToX y < 3 * ε₀ / 4) => le_of_lt hy
    have hK_sub_mid : K ⊆ U_mid := fun y hy => by
      change distToX y ≤ ε₀ / 2 at hy
      change distToX y < 3 * ε₀ / 4
      linarith
    exact hK_sub_mid.trans (interior_maximal hsub hU_mid_open)
  have hK'_sub_N : K' ⊆ N := by
    intro y hy
    refine ⟨r₀ y, hr₀_mem y, ?_⟩
    change distToX y ≤ 3 * ε₀ / 4 at hy
    linarith
  obtain ⟨χ, hχ_one, hχ_zero, _⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, HSpace n) (n := (⊤ : ℕ∞)) hK_closed hK_sub_int
  have hχ_cd : ContDiff ℝ ∞ χ := by
    rw [← contMDiff_iff_contDiff]
    exact χ.contMDiff
  let r : HSpace n → HSpace n := fun y => if y ∈ N then χ y • r₀ y else 0
  have hr_cd_inf : ContDiff ℝ ∞ r := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hyN : y ∈ N
    · have hev : r =ᶠ[𝓝 y] fun y' => χ y' • r₀ y' := by
        refine Filter.eventually_of_mem (hN_open.mem_nhds hyN) fun y' hy' => ?_
        simp only [r, if_pos hy']
      exact ((hχ_cd.contDiffAt).smul (hr₀_cd y hyN)).congr_of_eventuallyEq hev
    · have hyK' : y ∈ K'ᶜ := fun h => hyN (hK'_sub_N h)
      have hev : r =ᶠ[𝓝 y] fun _ => (0 : HSpace n) := by
        refine Filter.eventually_of_mem (hK'_closed.isOpen_compl.mem_nhds hyK') fun y' hy' => ?_
        dsimp only
        by_cases hy'N : y' ∈ N
        · simp only [r, if_pos hy'N, hχ_zero y' hy', zero_smul]
        · simp only [r, if_neg hy'N]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hr_cd : ∀ m : ℕ, ContDiff ℝ m r := fun m => hr_cd_inf.of_le (WithTop.coe_le_coe.2 le_top)
  have hmem_K_of_near : ∀ x ∈ X, ∀ y : HSpace n, ret_frobDist y x < ε₀ / 2 → y ∈ K := by
    intro x hx y hy
    change distToX y ≤ ε₀ / 2
    exact le_of_lt (lt_of_le_of_lt (hr₀_dist_min y x hx) hy)
  have hχ_on_K : ∀ y ∈ K, χ y = 1 := fun y hy => hχ_one.self_of_nhdsSet y hy
  let ε : ℝ := ε₀ / (2 * ((n + 1 : ℕ) : ℝ))
  have hε : 0 < ε := by positivity
  refine ⟨r, ε, hε, hr_cd, ?_, ?_⟩
  · intro x hx
    have hxK : x ∈ K := hmem_K_of_near x hx x (by simp [ret_frobDist_self]; positivity)
    have hxN : x ∈ N := hK'_sub_N (interior_subset (hK_sub_int hxK))
    simp only [r, if_pos hxN, hχ_on_K x hxK, one_smul]
    exact hr₀_self x hx
  · intro x hx y hy
    have hy_frob : ret_frobDist y x < ε₀ / 2 := by
      calc
        ret_frobDist y x ≤ ((n + 1 : ℕ) : ℝ) * ‖y - x‖ := ret_frobDist_le_norm_sub y x
        _ < ((n + 1 : ℕ) : ℝ) * ε := by gcongr
        _ = ε₀ / 2 := by simp only [ε]; field_simp
    have hyK : y ∈ K := hmem_K_of_near x hx y hy_frob
    have hyN : y ∈ N := hK'_sub_N (interior_subset (hK_sub_int hyK))
    simp only [r, if_pos hyN, hχ_on_K y hyK, one_smul]
    exact hr₀_mem y

end SmoothRetraction


/-! ## Vertex-Affine Approximation & Snap Homotopy -/

section VertexApprox

/-- A `k`-simplex in a normed space is `ε`-small if all pairs of its points are within `ε`. -/
def SmallSimplex {k : ℕ} {E : Type*} [NormedAddCommGroup E] (ε : ℝ) (s : Simplex k E) : Prop :=
  ∀ t t' : BarySimplex k, ‖s t - s t'‖ < ε

/-- A `k`-chain in a normed space is `ε`-small if every simplex in its support is `ε`-small. -/
def SmallChain {k : ℕ} {E : Type*} [NormedAddCommGroup E] (ε : ℝ) (c : Chain k E) : Prop :=
  ∀ s, c s ≠ 0 → SmallSimplex ε s

lemma va_smallSimplex_face {m : ℕ} {E : Type*} [NormedAddCommGroup E] {ε : ℝ}
    {s : Simplex (m + 1) E} (hs : SmallSimplex ε s) (i : Fin (m + 2)) :
    SmallSimplex ε (simplexFace s i) := fun t t' =>
  hs (_root_.stdSimplex.map i.succAbove t) (_root_.stdSimplex.map i.succAbove t')

/-- The boundary of an `ε`-small chain is `ε`-small. -/
theorem smallChain_boundary {m : ℕ} {E : Type*} [NormedAddCommGroup E] {ε : ℝ}
    {c : Chain (m + 1) E} (hc : SmallChain ε c) : SmallChain ε (boundary m c) := by
  intro u hu
  have hmem : boundary m c ∈ Finsupp.supported ℚ ℚ {v : Simplex m E | SmallSimplex ε v} := by
    unfold boundary
    rw [Finsupp.linearCombination_apply]
    refine Submodule.finsuppSum_mem _ _ _ _ fun s hs => ?_
    refine Submodule.smul_mem _ _ ?_
    refine Submodule.sum_mem _ fun i _ => ?_
    exact Finsupp.single_mem_supported ℚ _ (va_smallSimplex_face (hc s hs) i)
  rw [Finsupp.mem_supported] at hmem
  exact hmem (Finsupp.mem_support_iff.mpr hu)

/-- Vertex-affine approximation of a `k`-simplex `s` in a normed vector space. -/
noncomputable def vertexAff {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Simplex k E) : Simplex k E :=
  ⟨fun t => ∑ i : Fin (k + 1), t.val i • s (_root_.stdSimplex.vertex i),
    continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_subtype_val).smul continuous_const⟩

/-- Smooth ambient affine extension of `vertexAff s` on `Param k`. -/
def vertexAffParam {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Simplex k E) (u : Param k) : E :=
  (1 - ∑ a : Fin k, u a) • s (_root_.stdSimplex.vertex 0) +
    ∑ a : Fin k, u a • s (_root_.stdSimplex.vertex a.succ)

lemma contDiff_vertexAffParam {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Simplex k E) : ∀ r : ℕ, ContDiff ℝ r (vertexAffParam s) := by
  intro r
  unfold vertexAffParam
  refine ((contDiff_const.sub (ContDiff.sum fun a _ => contDiff_apply ℝ ℝ a)).smul
    contDiff_const).add ?_
  exact ContDiff.sum fun a _ => (contDiff_apply ℝ ℝ a).smul contDiff_const

lemma vertexAffParam_bary {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Simplex k E) (t : BarySimplex k) :
    vertexAffParam s (fun a => t.val a.succ) = vertexAff s t := by
  simp only [vertexAffParam, vertexAff, ContinuousMap.coe_mk]
  rw [Fin.sum_univ_succ]
  congr 1
  congr 1
  have hsum := t.property.2
  rw [Fin.sum_univ_succ] at hsum
  linarith

lemma simplexFace_vertexAff {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Simplex (k + 1) E) (i : Fin (k + 2)) :
    simplexFace (vertexAff s) i = vertexAff (simplexFace s i) := by
  ext t
  change (∑ j : Fin (k + 2), (_root_.stdSimplex.map i.succAbove t).val j •
      s (_root_.stdSimplex.vertex j)) =
    ∑ a : Fin (k + 1), t.val a •
      s (_root_.stdSimplex.map i.succAbove (_root_.stdSimplex.vertex a))
  simp_rw [_root_.stdSimplex.map_vertex]
  have hmap : ∀ j : Fin (k + 2),
      (_root_.stdSimplex.map i.succAbove t).val j =
        ∑ a : Fin (k + 1) with i.succAbove a = j, t.val a := fun j => by
    change (FunOnFinite.linearMap ℝ ℝ i.succAbove t.val) j = _
    rw [FunOnFinite.linearMap_apply_apply]
  simp_rw [hmap, Finset.sum_smul]
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ => x.2) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro ⟨j₁, a₁⟩ hx₁ ⟨j₂, a₂⟩ hx₂ ha
    simp only at ha; subst ha
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
    have hj : j₁ = j₂ := hx₁.symm.trans hx₂
    subst hj; rfl
  · intro a _
    exact ⟨⟨i.succAbove a, a⟩, by simp, rfl⟩
  · intro ⟨j, a⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [hx]

theorem norm_vertexAff_sub_lt {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ε : ℝ} {s : Simplex k E} (hs : SmallSimplex ε s) (t : BarySimplex k) :
    ‖vertexAff s t - s (_root_.stdSimplex.vertex 0)‖ < ε := by
  have hdiff : vertexAff s t - s (_root_.stdSimplex.vertex 0) =
      ∑ i : Fin (k + 1),
        t.val i • (s (_root_.stdSimplex.vertex i) - s (_root_.stdSimplex.vertex 0)) := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, t.property.2, one_smul]
    rfl
  rw [hdiff]
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun i : Fin (k + 1) => ‖s (_root_.stdSimplex.vertex i) - s (_root_.stdSimplex.vertex 0)‖)
  have hM_lt : M < ε := by
    rw [Finset.sup'_lt_iff]
    intro i _
    exact hs (_root_.stdSimplex.vertex i) (_root_.stdSimplex.vertex 0)
  calc
    ‖∑ i : Fin (k + 1),
        t.val i • (s (_root_.stdSimplex.vertex i) - s (_root_.stdSimplex.vertex 0))‖
        ≤ ∑ i : Fin (k + 1),
            ‖t.val i • (s (_root_.stdSimplex.vertex i) - s (_root_.stdSimplex.vertex 0))‖ :=
          norm_sum_le _ _
    _ = ∑ i : Fin (k + 1),
          t.val i * ‖s (_root_.stdSimplex.vertex i) - s (_root_.stdSimplex.vertex 0)‖ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [norm_smul, Real.norm_of_nonneg (t.property.1 i)]
    _ ≤ ∑ i : Fin (k + 1), t.val i * M := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact mul_le_mul_of_nonneg_left
            (Finset.le_sup' (fun i : Fin (k + 1) =>
              ‖s (_root_.stdSimplex.vertex i) - s (_root_.stdSimplex.vertex 0)‖)
              (Finset.mem_univ i))
            (t.property.1 i)
    _ = (∑ i : Fin (k + 1), t.val i) * M := (Finset.sum_mul _ _ _).symm
    _ = M := by rw [t.property.2, one_mul]
    _ < ε := hM_lt

/-- Smooth snap of a simplex `s`: vertex-affine approximation followed by `r`. -/
noncomputable def smoothSnapSimplex {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : C(E, E)) (s : Simplex k E) : Simplex k E :=
  r.comp (vertexAff s)

/-- Smooth snap operator on chains: replaces each simplex `s` with `r ∘ vertexAff s`. -/
noncomputable def smoothSnapChain {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : C(E, E)) : Chain k E →ₗ[ℚ] Chain k E :=
  Finsupp.linearCombination ℚ fun s => Finsupp.single (smoothSnapSimplex r s) (1 : ℚ)

lemma va_smoothSnapChain_single {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : C(E, E)) (s : Simplex k E) (q : ℚ) :
    smoothSnapChain r (Finsupp.single s q) = Finsupp.single (smoothSnapSimplex r s) q := by
  simp [smoothSnapChain, Finsupp.smul_single]

lemma va_simplexFace_smoothSnapSimplex {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : C(E, E)) (s : Simplex (m + 1) E) (i : Fin (m + 2)) :
    simplexFace (smoothSnapSimplex r s) i = smoothSnapSimplex r (simplexFace s i) := by
  ext t
  change r (simplexFace (vertexAff s) i t) = r (vertexAff (simplexFace s i) t)
  rw [simplexFace_vertexAff]

theorem boundary_smoothSnapChain {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : C(E, E)) (c : Chain (m + 1) E) :
    boundary m (smoothSnapChain r c) = smoothSnapChain r (boundary m c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single s q =>
    rw [va_smoothSnapChain_single]
    have hs : Finsupp.single s q = q • Finsupp.single s (1 : ℚ) := by simp [Finsupp.smul_single]
    have hps : Finsupp.single (smoothSnapSimplex r s) q =
        q • Finsupp.single (smoothSnapSimplex r s) (1 : ℚ) := by simp [Finsupp.smul_single]
    rw [hs, hps, map_smul, map_smul, map_smul]
    congr 1
    simp only [boundary, Finsupp.linearCombination_single, one_smul, map_sum,
      va_smoothSnapChain_single, va_simplexFace_smoothSnapSimplex]

lemma va_isSmoothSimplex_vertexAff {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Simplex k E) : IsSmoothSimplex (vertexAff s) :=
  ⟨vertexAffParam s, contDiff_vertexAffParam s, fun t => vertexAffParam_bary s t⟩

theorem isSmoothChain_smoothSnapChain {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : C(E, E)} (hr : ∀ m : ℕ, ContDiff ℝ m r) (c : Chain k E) :
    IsSmoothChain (smoothSnapChain r c) := by
  rw [← mem_smoothChains_iff]
  unfold smoothSnapChain
  rw [Finsupp.linearCombination_apply]
  refine Submodule.finsuppSum_mem _ _ _ _ fun s _ => ?_
  refine Submodule.smul_mem _ _ ?_
  exact Finsupp.single_mem_supported ℚ _
    (isSmoothSimplex_pushSimplex hr (va_isSmoothSimplex_vertexAff s))

theorem chainIn_smoothSnapChain {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Set E} {ε : ℝ} {r : C(E, E)} {c : Chain k E}
    (hcX : ChainIn X c) (hcS : SmallChain ε c)
    (hr : ∀ x ∈ X, ∀ y : E, ‖y - x‖ < ε → r y ∈ X) :
    ChainIn X (smoothSnapChain r c) := by
  intro u hu t
  have hmem : smoothSnapChain r c ∈ Finsupp.supported ℚ ℚ {v : Simplex k E | ∀ y, v y ∈ X} := by
    unfold smoothSnapChain
    rw [Finsupp.linearCombination_apply]
    refine Submodule.finsuppSum_mem _ _ _ _ fun s hs => ?_
    refine Submodule.smul_mem _ _ ?_
    refine Finsupp.single_mem_supported ℚ _ ?_
    intro y
    exact hr (s (_root_.stdSimplex.vertex 0)) (hcX s hs (_root_.stdSimplex.vertex 0))
      (vertexAff s y) (norm_vertexAff_sub_lt (hcS s hs) y)
  rw [Finsupp.mem_supported] at hmem
  exact hmem (Finsupp.mem_support_iff.mpr hu) t

/-- Straight-line homotopy from `s` (at `τ = 0`) to `vertexAff s` (at `τ = 1`), composed with `r`. -/
noncomputable def snapH {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : C(E, E)) (s : Simplex k E) : C(ℝ × BarySimplex k, E) :=
  ⟨fun p => r ((1 - p.1) • s p.2 + p.1 • vertexAff s p.2),
    r.continuous.comp
      (((continuous_const.sub continuous_fst).smul (s.continuous.comp continuous_snd)).add
        (continuous_fst.smul ((vertexAff s).continuous.comp continuous_snd)))⟩

/-- Straight-line snap homotopy operator on chains. -/
noncomputable def snapHomotopy {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : C(E, E)) : Chain k E →ₗ[ℚ] Chain (k + 1) E :=
  Finsupp.linearCombination ℚ fun s =>
    prism (snapH r s) (Finsupp.single (ContinuousMap.id (BarySimplex k)) (1 : ℚ))

lemma va_snapH_face {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : C(E, E)) (s : Simplex (m + 1) E) (i : Fin (m + 2))
    (τ : ℝ) (t : BarySimplex m) :
    snapH r (simplexFace s i) (τ, t) =
      snapH r s (τ, _root_.stdSimplex.map i.succAbove t) := by
  simp only [snapH, ContinuousMap.coe_mk]
  congr 2
  congr 1
  rw [← simplexFace_vertexAff]
  rfl

lemma va_prismSimplex_snapH_face {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : C(E, E)) (s : Simplex (m + 1) E) (i : Fin (m + 2)) (q : Fin (m + 1)) :
    prismSimplex (snapH r (simplexFace s i)) (ContinuousMap.id (BarySimplex m)) q =
      prismSimplex (snapH r s) (simplexFace (ContinuousMap.id (BarySimplex (m + 1))) i) q := by
  ext t
  change snapH r (simplexFace s i) (prismTime m q t, prismSpace m q t) =
    snapH r s (prismTime m q t, _root_.stdSimplex.map i.succAbove (prismSpace m q t))
  exact va_snapH_face r s i (prismTime m q t) (prismSpace m q t)

lemma va_prism_snapH_face {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : C(E, E)) (s : Simplex (m + 1) E) (i : Fin (m + 2)) :
    prism (snapH r (simplexFace s i)) (Finsupp.single (ContinuousMap.id (BarySimplex m)) (1 : ℚ)) =
      prism (snapH r s)
        (Finsupp.single (simplexFace (ContinuousMap.id (BarySimplex (m + 1))) i) (1 : ℚ)) := by
  rw [prism_single, prism_single]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [va_prismSimplex_snapH_face]

lemma va_pushChain_homotopyAt_snapH_one {k : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (r : C(E, E)) (s : Simplex k E) :
    pushChain (homotopyAt (snapH r s) 1)
        (Finsupp.single (ContinuousMap.id (BarySimplex k)) (1 : ℚ)) =
      Finsupp.single (smoothSnapSimplex r s) (1 : ℚ) := by
  rw [pushChain_single]
  congr 1
  ext t
  change snapH r s (1, t) = r (vertexAff s t)
  simp [snapH]

lemma va_pushChain_homotopyAt_snapH_zero {k : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (r : C(E, E)) (s : Simplex k E) :
    pushChain (homotopyAt (snapH r s) 0)
        (Finsupp.single (ContinuousMap.id (BarySimplex k)) (1 : ℚ)) =
      Finsupp.single (pushSimplex r s) (1 : ℚ) := by
  rw [pushChain_single]
  congr 1
  ext t
  change snapH r s (0, t) = r (s t)
  simp [snapH]

theorem boundary_snapHomotopy_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : C(E, E)) (c : Chain 0 E) :
    boundary 0 (snapHomotopy r c) = smoothSnapChain r c - pushChain r c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]; abel
  | single s q =>
    have hq : Finsupp.single s q = q • Finsupp.single s (1 : ℚ) := by simp [Finsupp.smul_single]
    rw [hq, map_smul, map_smul, map_smul, map_smul, ← smul_sub]
    congr 1
    simp only [snapHomotopy, Finsupp.linearCombination_single, one_smul,
      va_smoothSnapChain_single, pushChain_single]
    rw [boundary_prism_zero, va_pushChain_homotopyAt_snapH_one, va_pushChain_homotopyAt_snapH_zero]

theorem boundary_snapHomotopy {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : C(E, E)) (c : Chain (m + 1) E) :
    boundary (m + 1) (snapHomotopy r c) + snapHomotopy r (boundary m c) =
      smoothSnapChain r c - pushChain r c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add]
    calc
      (boundary (m + 1) (snapHomotopy r a) + boundary (m + 1) (snapHomotopy r b)) +
        (snapHomotopy r (boundary m a) + snapHomotopy r (boundary m b))
          = (boundary (m + 1) (snapHomotopy r a) + snapHomotopy r (boundary m a)) +
            (boundary (m + 1) (snapHomotopy r b) + snapHomotopy r (boundary m b)) := by abel
      _ = (smoothSnapChain r a - pushChain r a) + (smoothSnapChain r b - pushChain r b) := by
            rw [ha, hb]
      _ = (smoothSnapChain r a + smoothSnapChain r b) - (pushChain r a + pushChain r b) := by abel
  | single s q =>
    have hq : Finsupp.single s q = q • Finsupp.single s (1 : ℚ) := by simp [Finsupp.smul_single]
    rw [hq, map_smul, map_smul, map_smul, map_smul, map_smul, map_smul, ← smul_add, ← smul_sub]
    congr 1
    have h1 : snapHomotopy r (Finsupp.single s (1 : ℚ)) =
        prism (snapH r s) (Finsupp.single (ContinuousMap.id (BarySimplex (m + 1))) (1 : ℚ)) := by
      simp [snapHomotopy]
    have h2 : snapHomotopy r (boundary m (Finsupp.single s (1 : ℚ))) =
        prism (snapH r s)
          (boundary m (Finsupp.single (ContinuousMap.id (BarySimplex (m + 1))) (1 : ℚ))) := by
      simp only [boundary, Finsupp.linearCombination_single, one_smul, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hs1 : Finsupp.single (simplexFace s i) ((-1 : ℚ) ^ i.val) =
          ((-1 : ℚ) ^ i.val) • Finsupp.single (simplexFace s i) (1 : ℚ) := by
        simp [Finsupp.smul_single]
      have hid1 : Finsupp.single (simplexFace (ContinuousMap.id (BarySimplex (m + 1))) i)
          ((-1 : ℚ) ^ i.val) =
          ((-1 : ℚ) ^ i.val) •
            Finsupp.single (simplexFace (ContinuousMap.id (BarySimplex (m + 1))) i) (1 : ℚ) := by
        simp [Finsupp.smul_single]
      rw [hs1, hid1, map_smul, map_smul]
      congr 1
      simp only [snapHomotopy, Finsupp.linearCombination_single, one_smul]
      exact va_prism_snapH_face r s i
    rw [h1, h2, boundary_prism_add_prism_boundary, va_pushChain_homotopyAt_snapH_one,
      va_pushChain_homotopyAt_snapH_zero, va_smoothSnapChain_single, pushChain_single]

theorem pushChain_eq_self_of_chainIn {k : ℕ} {E : Type*} [TopologicalSpace E]
    {X : Set E} {r : C(E, E)} {c : Chain k E}
    (hc : ChainIn X c) (hr : ∀ x ∈ X, r x = x) :
    pushChain r c = c := by
  have hsum : pushChain r c = Finsupp.sum c fun s q => q • Finsupp.single (pushSimplex r s) (1 : ℚ) := by
    unfold pushChain
    rw [Finsupp.linearCombination_apply]
  rw [hsum, Finsupp.sum]
  calc
    ∑ s ∈ c.support, c s • Finsupp.single (pushSimplex r s) (1 : ℚ)
        = ∑ s ∈ c.support, Finsupp.single s (c s) := by
          refine Finset.sum_congr rfl fun s hs => ?_
          have hne : c s ≠ 0 := Finsupp.mem_support_iff.mp hs
          have hps : pushSimplex r s = s := by
            ext t
            exact hr (s t) (hc s hne t)
          rw [hps, Finsupp.smul_single, smul_eq_mul, mul_one]
    _ = c := Finsupp.sum_single c

theorem chainIn_snapHomotopy {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Set E} {ε : ℝ} {r : C(E, E)} {c : Chain k E}
    (hcX : ChainIn X c) (hcS : SmallChain ε c)
    (hr : ∀ x ∈ X, ∀ y : E, ‖y - x‖ < ε → r y ∈ X) :
    ChainIn X (snapHomotopy r c) := by
  intro u hu t
  have hmem : snapHomotopy r c ∈ Finsupp.supported ℚ ℚ {v : Simplex (k + 1) E | ∀ y, v y ∈ X} := by
    unfold snapHomotopy
    rw [Finsupp.linearCombination_apply]
    refine Submodule.finsuppSum_mem _ _ _ _ fun s hs => ?_
    refine Submodule.smul_mem _ _ ?_
    rw [prism_single]
    refine Submodule.sum_mem _ fun p _ => ?_
    refine Finsupp.single_mem_supported ℚ _ ?_
    intro y
    let τ : ℝ := prismTime k p y
    let t' : BarySimplex k := prismSpace k p y
    have hτ : τ ∈ Set.Icc (0 : ℝ) 1 := prismTime_mem_Icc p y
    have hv₀ : s (_root_.stdSimplex.vertex 0) ∈ X := hcX s hs (_root_.stdSimplex.vertex 0)
    have hs1 : ‖s t' - s (_root_.stdSimplex.vertex 0)‖ < ε :=
      hcS s hs t' (_root_.stdSimplex.vertex 0)
    have hs2 : ‖vertexAff s t' - s (_root_.stdSimplex.vertex 0)‖ < ε :=
      norm_vertexAff_sub_lt (hcS s hs) t'
    have hcomb : ((1 - τ) • s t' + τ • vertexAff s t') - s (_root_.stdSimplex.vertex 0) =
        (1 - τ) • (s t' - s (_root_.stdSimplex.vertex 0)) +
          τ • (vertexAff s t' - s (_root_.stdSimplex.vertex 0)) := by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul]
      simp
    have hnorm : ‖((1 - τ) • s t' + τ • vertexAff s t') - s (_root_.stdSimplex.vertex 0)‖ < ε := by
      rw [hcomb]
      let M : ℝ := max ‖s t' - s (_root_.stdSimplex.vertex 0)‖
        ‖vertexAff s t' - s (_root_.stdSimplex.vertex 0)‖
      have hM : M < ε := max_lt hs1 hs2
      have h1τ : 0 ≤ 1 - τ := sub_nonneg.mpr hτ.2
      calc
        ‖(1 - τ) • (s t' - s (_root_.stdSimplex.vertex 0)) +
            τ • (vertexAff s t' - s (_root_.stdSimplex.vertex 0))‖
            ≤ ‖(1 - τ) • (s t' - s (_root_.stdSimplex.vertex 0))‖ +
              ‖τ • (vertexAff s t' - s (_root_.stdSimplex.vertex 0))‖ := norm_add_le _ _
        _ = (1 - τ) * ‖s t' - s (_root_.stdSimplex.vertex 0)‖ +
              τ * ‖vertexAff s t' - s (_root_.stdSimplex.vertex 0)‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg h1τ, Real.norm_of_nonneg hτ.1]
        _ ≤ (1 - τ) * M + τ * M :=
              add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) h1τ)
                (mul_le_mul_of_nonneg_left (le_max_right _ _) hτ.1)
        _ = M := by ring
        _ < ε := hM
    exact hr _ hv₀ _ hnorm
  rw [Finsupp.mem_supported] at hmem
  exact hmem (Finsupp.mem_support_iff.mpr hu) t

lemma va_isSmoothSimplex_prismSimplex_snapH {k : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : C(E, E)} (hr : ∀ m : ℕ, ContDiff ℝ m r)
    {s : Simplex k E} (hs : IsSmoothSimplex s) (p : Fin (k + 1)) :
    IsSmoothSimplex (prismSimplex (snapH r s) (ContinuousMap.id (BarySimplex k)) p) := by
  obtain ⟨g, hg, hgs⟩ := hs
  refine ⟨fun u => r ((1 - prismTimeAff k p u) • g (prismSpaceAff k p u) +
      prismTimeAff k p u • vertexAffParam s (prismSpaceAff k p u)), ?_, ?_⟩
  · intro m
    refine (hr m).comp ?_
    refine ContDiff.add ?_ ?_
    · exact (contDiff_const.sub (contDiff_prismTimeAff k p m)).smul
        ((hg m).comp (contDiff_prismSpaceAff k p m))
    · exact (contDiff_prismTimeAff k p m).smul
        ((contDiff_vertexAffParam s m).comp (contDiff_prismSpaceAff k p m))
  · intro t
    change r ((1 - prismTimeAff k p (fun l => t.val l.succ)) •
        g (prismSpaceAff k p (fun l => t.val l.succ)) +
        prismTimeAff k p (fun l => t.val l.succ) •
          vertexAffParam s (prismSpaceAff k p (fun l => t.val l.succ))) =
      snapH r s (prismTime k p t, prismSpace k p t)
    rw [prismTimeAff_bary, prismSpaceAff_bary, hgs, vertexAffParam_bary]
    rfl

theorem isSmoothChain_snapHomotopy {k : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : C(E, E)} (hr : ∀ m : ℕ, ContDiff ℝ m r)
    {c : Chain k E} (hc : IsSmoothChain c) :
    IsSmoothChain (snapHomotopy r c) := by
  rw [← mem_smoothChains_iff]
  unfold snapHomotopy
  rw [Finsupp.linearCombination_apply]
  refine Submodule.finsuppSum_mem _ _ _ _ fun s hs => ?_
  refine Submodule.smul_mem _ _ ?_
  rw [prism_single]
  refine Submodule.sum_mem _ fun p _ => ?_
  exact Finsupp.single_mem_supported ℚ _
    (va_isSmoothSimplex_prismSimplex_snapH hr (hc s hs) p)

end VertexApprox

/-! ## Continuous Hodge-Stokes Bridge: Smoothing Relative to Boundary (Zero Sorry) -/

section ContinuousStokes

lemma cs_chainIn_sub {k : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E}
    {a b : Chain k E} (ha : ChainIn X a) (hb : ChainIn X b) : ChainIn X (a - b) := by
  intro s hs t
  have hs' : a s ≠ 0 ∨ b s ≠ 0 := by
    by_contra h
    push Not at h
    apply hs
    simp [Finsupp.sub_apply, h.1, h.2]
  rcases hs' with h | h
  · exact ha s h t
  · exact hb s h t

lemma cs_chainIn_boundary {m : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E}
    {c : Chain (m + 1) E} (hc : ChainIn X c) : ChainIn X (boundary m c) := by
  have hmem : boundary m c ∈ Finsupp.supported ℚ ℚ {s : Simplex m E | ∀ t, s t ∈ X} := by
    unfold boundary
    rw [Finsupp.linearCombination_apply]
    refine Submodule.finsuppSum_mem _ _ _ _ fun s hs => ?_
    refine Submodule.smul_mem _ _ ?_
    refine Submodule.sum_mem _ fun i _ => ?_
    refine Finsupp.single_mem_supported ℚ _ ?_
    intro t
    exact hc s hs (_root_.stdSimplex.map i.succAbove t)
  exact (chain_mem_supported_iff _ _).1 hmem

lemma cs_boundary_comp_boundary_single {k : ℕ} {E : Type*} [TopologicalSpace E]
    (s : Simplex (k + 2) E) :
    boundary k (boundary (k + 1) (Finsupp.single s (1 : ℚ))) = 0 := by
  have hs : Finsupp.single s (1 : ℚ) =
      sdRealize s (Finsupp.single (idVerts (k + 2)) (1 : ℚ)) := by
    rw [sdRealize_single, comp_affSimplex_idVerts]
  rw [hs, boundary_sdRealize, boundary_sdRealize, vboundary_vboundary, map_zero]

theorem cs_boundary_comp_boundary {k : ℕ} {E : Type*} [TopologicalSpace E]
    (c : Chain (k + 2) E) :
    boundary k (boundary (k + 1) c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb, add_zero]
  | single s q =>
    rw [single_eq_smul, map_smul, map_smul, cs_boundary_comp_boundary_single, smul_zero]

/-- Smooth chains agree with continuous singular chains relative to a smooth boundary:
every continuous chain `b` in `X` with `IsSmoothChain (boundary m b)` admits a smooth
replacement `b'` in `X` with `boundary m b' = boundary m b`. -/
theorem smoothing_rel_boundary {n d : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X) {m : ℕ}
    (b : Chain (m + 1) (HSpace n)) (hbX : ChainIn X b) (hbd : IsSmoothChain (boundary m b)) :
    ∃ b' : Chain (m + 1) (HSpace n), ChainIn X b' ∧ IsSmoothChain b' ∧
      boundary m b' = boundary m b := by
  obtain ⟨r, ε, hε, hr_cd, hr_id, hr_mem⟩ := exists_smooth_retraction hX
  let rC : C(HSpace n, HSpace n) := ⟨r, (hr_cd 0).continuous⟩
  obtain ⟨N, hN⟩ := exists_sdChain_iterate_small b hε
  let bN : Chain (m + 1) (HSpace n) := (sdChain (m + 1) (HSpace n))^[N] b
  let dN : Chain m (HSpace n) := (sdChain m (HSpace n))^[N] (boundary m b)
  let Kdb : Chain (m + 1) (HSpace n) := snapHomotopy rC dN
  let Tdb : Chain (m + 1) (HSpace n) := sdHomIter m (HSpace n) N (boundary m b)
  let b' : Chain (m + 1) (HSpace n) := smoothSnapChain rC bN - Kdb - Tdb
  have hbN_small : SmallChain ε bN := fun s' hs' t t' => hN s' hs' t t'
  have hbN_bd : boundary m bN = dN := boundary_sdChain_iterate N b
  have hdN_small : SmallChain ε dN := by
    rw [← hbN_bd]
    exact smallChain_boundary hbN_small
  have hbN_X : ChainIn X bN := chainIn_sdChain_iterate hbX
  have hd_X : ChainIn X (boundary m b) := cs_chainIn_boundary hbX
  have hdN_X : ChainIn X dN := chainIn_sdChain_iterate hd_X
  have hdN_S : IsSmoothChain dN := isSmoothChain_sdChain_iterate hbd
  refine ⟨b', ?_, ?_, ?_⟩
  · refine cs_chainIn_sub (cs_chainIn_sub ?_ ?_) ?_
    · exact chainIn_smoothSnapChain hbN_X hbN_small hr_mem
    · exact chainIn_snapHomotopy hdN_X hdN_small hr_mem
    · exact chainIn_sdHomIter hd_X
  · refine isSmoothChain_sub (isSmoothChain_sub ?_ ?_) ?_
    · exact isSmoothChain_smoothSnapChain (r := rC) hr_cd bN
    · exact isSmoothChain_snapHomotopy (r := rC) hr_cd hdN_S
    · exact isSmoothChain_sdHomIter hbd
  · have hr_push : pushChain rC dN = dN := pushChain_eq_self_of_chainIn hdN_X hr_id
    cases m with
    | zero =>
      rw [map_sub, map_sub, boundary_smoothSnapChain, hbN_bd,
        boundary_snapHomotopy_zero, hr_push, boundary_sdHomIter_zero]
      abel
    | succ j =>
      have hdd : boundary j (boundary (j + 1) b) = 0 := cs_boundary_comp_boundary b
      have hK_bd := boundary_snapHomotopy rC dN
      have hK_dN : boundary j dN = 0 := by
        dsimp only [dN]
        rw [boundary_sdChain_iterate, hdd]
        have hsd0 : ∀ M : ℕ, (sdChain j (HSpace n))^[M] 0 = 0 := fun M => by
          induction M with
          | zero => rfl
          | succ M ih => rw [Function.iterate_succ_apply', ih, map_zero]
        exact hsd0 N
      rw [hK_dN, map_zero, add_zero, hr_push] at hK_bd
      have hT_bd := boundary_sdHomIter N (boundary (j + 1) b)
      rw [hdd, map_zero, add_zero] at hT_bd
      rw [map_sub, map_sub, boundary_smoothSnapChain, hbN_bd, hK_bd, hT_bd]
      abel

/-- Theorem A extended to ANY continuous bounding chain in `X` with smooth boundary. -/
theorem period_boundary_eq_zero_continuous {n d k : ℕ} {X : Set (HSpace n)}
    (hX : SmoothProj n d X) {ω : AmbientForm (HSpace n) (2 * k)} (hω : OffDiagonalTest X d k ω)
    {b : Chain (2 * k + 1) (HSpace n)} (hbX : ChainIn X b)
    (hbd : IsSmoothChain (boundary (2 * k) b)) :
    period ω (boundary (2 * k) b) = 0 := by
  obtain ⟨b', hb'X, hb'S, hb'⟩ := smoothing_rel_boundary hX b hbX hbd
  rw [← hb']
  exact period_boundary_eq_zero hX hω hb'X hb'S

/-- Full Hodge-Stokes period invariance matching `main`'s conclusion: if two smooth `2k`-chains
in `X` differ by the boundary of an arbitrary continuous `(2k+1)`-chain in `X`, their periods
agree against every off-diagonal test form. -/
theorem period_eq_of_homologous_continuous {n d k : ℕ} {X : Set (HSpace n)}
    (hX : SmoothProj n d X) {ω : AmbientForm (HSpace n) (2 * k)} (hω : OffDiagonalTest X d k ω)
    {c₁ c₂ : Chain (2 * k) (HSpace n)} (hc₁ : IsSmoothChain c₁) (hc₂ : IsSmoothChain c₂)
    {b : Chain (2 * k + 1) (HSpace n)} (hbX : ChainIn X b)
    (hdiff : boundary (2 * k) b = c₁ - c₂) :
    period ω c₁ = period ω c₂ := by
  have h0 : period ω (c₁ - c₂) = 0 := by
    rw [← hdiff]
    exact period_boundary_eq_zero_continuous hX hω hbX (by rw [hdiff]; exact isSmoothChain_sub hc₁ hc₂)
  rw [period_sub] at h0
  exact sub_eq_zero.mp h0

end ContinuousStokes


/-! ## Continuous necessity and two-set excision (Claude)

`hodge_necessity_continuous`: `hodge_necessity_smooth` with an arbitrary continuous bounding chain.
`chain_split_of_open_cover`: after enough barycentric subdivisions, a chain in `U ∪ V` (open) splits
as a chain in `U` plus a chain in `V`; `homologous_split_of_open_cover`: for a cycle, the split is
homologous in `U ∪ V` to the original cycle. -/

section ClaudeExcision

/-- Necessity direction of Hodge, with an arbitrary continuous bounding chain `b` in `X`. -/
theorem hodge_necessity_continuous {n d k : ℕ} {X Y : Set (HSpace n)}
    (hX : SmoothProj n d X) (hY : SmoothProj n k Y) (hYX : Y ⊆ X) (hkd : k ≤ d)
    {c a : Chain (2 * k) (HSpace n)} {b : Chain (2 * k + 1) (HSpace n)}
    (hcS : IsSmoothChain c) (haY : ChainIn Y a) (haS : IsSmoothChain a)
    (hbX : ChainIn X b) (hdiff : boundary (2 * k) b = c - a) :
    ∀ ω : AmbientForm (HSpace n) (2 * k), OffDiagonalTest X d k ω → period ω c = 0 := by
  intro ω hω
  rw [period_eq_of_homologous_continuous hX hω hcS haS hbX hdiff]
  exact period_vanishes_on_smooth_subvariety hY hYX hkd hω haY haS

/-- Split a chain whose simplices each lie in `U` or in `V`. -/
lemma chain_split_of_forall {k : ℕ} {E : Type*} [TopologicalSpace E] {U V : Set E}
    (c : Chain k E) (hc : ∀ s, c s ≠ 0 → (∀ t, s t ∈ U) ∨ (∀ t, s t ∈ V)) :
    ∃ cU cV : Chain k E, ChainIn U cU ∧ ChainIn V cV ∧ c = cU + cV := by
  classical
  refine ⟨c.filter (fun s => ∀ t, s t ∈ U), c.filter (fun s => ¬ ∀ t, s t ∈ U), ?_, ?_,
    by rw [Finsupp.filter_add_filter_not]⟩
  · intro s hs
    rw [Finsupp.filter_apply] at hs
    by_contra h
    exact hs (if_neg h)
  · intro s hs
    rw [Finsupp.filter_apply] at hs
    by_cases h : ∀ t, s t ∈ U
    · exact (hs (if_neg (not_not.2 h))).elim
    · rw [if_pos h] at hs
      exact (hc s hs).resolve_left h

/-- Two-set excision at chain level: some iterated subdivision of a chain in the open union
`U ∪ V` is a chain in `U` plus a chain in `V`. -/
theorem chain_split_of_open_cover {k : ℕ} {E : Type*} [NormedAddCommGroup E] {U V : Set E}
    (hU : IsOpen U) (hV : IsOpen V) (c : Chain k E) (hc : ChainIn (U ∪ V) c) :
    ∃ N : ℕ, ∃ cU cV : Chain k E, ChainIn U cU ∧ ChainIn V cV ∧
      (sdChain k E)^[N] c = cU + cV := by
  classical
  have : CompactSpace (BarySimplex k) := sdh_compactSpace_barySimplex k
  let K : Set E := ⋃ s ∈ c.support, Set.range s
  have hK : IsCompact K :=
    c.support.isCompact_biUnion fun s _ => isCompact_range s.continuous
  have hKcov : K ⊆ ⋃ i : Bool, cond i U V := by
    intro x hx
    simp only [K, Set.mem_iUnion, Set.mem_range] at hx
    obtain ⟨s, hs, t, rfl⟩ := hx
    rcases hc s (Finsupp.mem_support_iff.1 hs) t with h | h
    · exact Set.mem_iUnion.2 ⟨true, h⟩
    · exact Set.mem_iUnion.2 ⟨false, h⟩
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric hK
    (fun i => by cases i <;> assumption) hKcov
  obtain ⟨N, hN⟩ := exists_sdChain_iterate_small c hδ
  refine ⟨N, chain_split_of_forall _ fun s' hs' => ?_⟩
  obtain ⟨s, hs, hs1⟩ := sdh_sdChain_iterate_ne_zero c N s' hs'
  obtain ⟨w, hw, -⟩ := sdChain_iterate_mesh s N s' hs1
  let t₀ : BarySimplex k := baryCenter k
  have hx : s' t₀ ∈ K := by
    simp only [K, Set.mem_iUnion, Set.mem_range]
    exact ⟨s, hs, affSimplex w t₀, by rw [hw]; rfl⟩
  obtain ⟨i, hi⟩ := hleb _ hx
  have hball : ∀ t, s' t ∈ cond i U V := fun t => hi (by
    rw [Metric.mem_ball, dist_eq_norm]
    exact hN s' hs' t t₀)
  cases i
  · exact Or.inr hball
  · exact Or.inl hball

/-- Two-set excision for cycles: a cycle in the open union `U ∪ V` is homologous in `U ∪ V`
to a chain in `U` plus a chain in `V`. -/
theorem homologous_split_of_open_cover {k : ℕ} {E : Type*} [NormedAddCommGroup E] {U V : Set E}
    (hU : IsOpen U) (hV : IsOpen V) (c : Chain (k + 1) E) (hc : ChainIn (U ∪ V) c)
    (hcy : boundary k c = 0) :
    ∃ cU cV : Chain (k + 1) E, ChainIn U cU ∧ ChainIn V cV ∧
      ∃ b : Chain (k + 2) E, ChainIn (U ∪ V) b ∧ boundary (k + 1) b = cU + cV - c := by
  obtain ⟨N, cU, cV, hcU, hcV, hsplit⟩ := chain_split_of_open_cover hU hV c hc
  refine ⟨cU, cV, hcU, hcV, sdHomIter (k + 1) E N c, chainIn_sdHomIter hc, ?_⟩
  have h := boundary_sdHomIter N c
  rw [hcy, map_zero, add_zero] at h
  rw [h, hsplit]

end ClaudeExcision


/-! ## Finite-cover excision (Claude)

`chain_split_of_finite_cover`: for a finite family of open sets `U i`, some iterated subdivision of
a chain in `⋃ i, U i` is a sum of chains `cs i` in `U i`, each a sub-chain of `sd^[N] c`.
`homologous_split_of_finite_cover`: a cycle in `X ⊆ ⋃ i, U i` is homologous in `X` to `∑ i, cs i`
with `cs i` in `X ∩ U i`; smoothness of the cycle passes to the pieces and to the bounding chain. -/

section ClaudeFiniteExcision

/-- A sub-chain (support inside the support of `d`) of a chain in `X` is in `X`. -/
lemma fx_chainIn_of_sub {k : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E} {a d : Chain k E}
    (had : ∀ s, a s ≠ 0 → d s ≠ 0) (hd : ChainIn X d) : ChainIn X a :=
  fun s hs t => hd s (had s hs) t

/-- A sub-chain of a smooth chain is smooth. -/
lemma fx_isSmoothChain_of_sub {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a d : Chain k E} (had : ∀ s, a s ≠ 0 → d s ≠ 0) (hd : IsSmoothChain d) : IsSmoothChain a :=
  fun s hs => hd s (had s hs)

/-- Split a chain whose simplices each lie in some `U i` into sub-chains `cs i` in `U i`. -/
lemma fx_chain_split_of_forall {ι : Type*} [Fintype ι] {k : ℕ} {E : Type*} [TopologicalSpace E]
    {U : ι → Set E} (d : Chain k E) (hd : ∀ s, d s ≠ 0 → ∃ i, ∀ t, s t ∈ U i) :
    ∃ cs : ι → Chain k E, (∀ i, ChainIn (U i) (cs i)) ∧ (∀ i s, cs i s ≠ 0 → d s ≠ 0) ∧
      d = ∑ i, cs i := by
  classical
  by_cases hι : Nonempty ι
  · obtain ⟨i₀⟩ := hι
    let f : Simplex k E → ι := fun s =>
      if h : ∃ i, ∀ t, s t ∈ U i then Classical.choose h else i₀
    refine ⟨fun i => d.filter (fun s => f s = i), fun i s hs t => ?_, fun i s hs => ?_, ?_⟩
    · rw [Finsupp.filter_apply] at hs
      by_cases hfi : f s = i
      · rw [if_pos hfi] at hs
        have h := hd s hs
        have hf : f s = Classical.choose h := dif_pos h
        rw [← hfi, hf]
        exact Classical.choose_spec h t
      · exact (hs (if_neg hfi)).elim
    · rw [Finsupp.filter_apply] at hs
      by_cases hfi : f s = i
      · rwa [if_pos hfi] at hs
      · exact (hs (if_neg hfi)).elim
    · ext s
      rw [Finsupp.finsetSum_apply]
      simp only [Finsupp.filter_apply]
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
  · have hι' : IsEmpty ι := not_nonempty_iff.1 hι
    have hd0 : d = 0 := by
      ext s
      by_contra hs
      obtain ⟨i, -⟩ := hd s hs
      exact hι'.false i
    refine ⟨fun _ => 0, fun i => (hι'.false i).elim, fun i => (hι'.false i).elim, ?_⟩
    rw [hd0, Finset.univ_eq_empty, Finset.sum_empty]

/-- Finite-cover excision at chain level. -/
theorem chain_split_of_finite_cover {ι : Type*} [Fintype ι] {k : ℕ} {E : Type*}
    [NormedAddCommGroup E] {U : ι → Set E} (hU : ∀ i, IsOpen (U i)) (c : Chain k E)
    (hc : ChainIn (⋃ i, U i) c) :
    ∃ N : ℕ, ∃ cs : ι → Chain k E, (∀ i, ChainIn (U i) (cs i)) ∧
      (∀ i s, cs i s ≠ 0 → ((sdChain k E)^[N] c) s ≠ 0) ∧ (sdChain k E)^[N] c = ∑ i, cs i := by
  classical
  have : CompactSpace (BarySimplex k) := sdh_compactSpace_barySimplex k
  let K : Set E := ⋃ s ∈ c.support, Set.range s
  have hK : IsCompact K :=
    c.support.isCompact_biUnion fun s _ => isCompact_range s.continuous
  have hKcov : K ⊆ ⋃ i, U i := by
    intro x hx
    simp only [K, Set.mem_iUnion, Set.mem_range] at hx
    obtain ⟨s, hs, t, rfl⟩ := hx
    exact hc s (Finsupp.mem_support_iff.1 hs) t
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric hK hU hKcov
  obtain ⟨N, hN⟩ := exists_sdChain_iterate_small c hδ
  refine ⟨N, fx_chain_split_of_forall _ fun s' hs' => ?_⟩
  obtain ⟨s, hs, hs1⟩ := sdh_sdChain_iterate_ne_zero c N s' hs'
  obtain ⟨w, hw, -⟩ := sdChain_iterate_mesh s N s' hs1
  let t₀ : BarySimplex k := baryCenter k
  have hx : s' t₀ ∈ K := by
    simp only [K, Set.mem_iUnion, Set.mem_range]
    exact ⟨s, hs, affSimplex w t₀, by rw [hw]; rfl⟩
  obtain ⟨i, hi⟩ := hleb _ hx
  exact ⟨i, fun t => hi (by
    rw [Metric.mem_ball, dist_eq_norm]
    exact hN s' hs' t t₀)⟩

/-- Finite-cover excision for cycles, keeping the ambient set `X` and smoothness. -/
theorem homologous_split_of_finite_cover {ι : Type*} [Fintype ι] {k : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Set E} {U : ι → Set E}
    (hU : ∀ i, IsOpen (U i)) (hXU : X ⊆ ⋃ i, U i) (c : Chain (k + 1) E) (hcX : ChainIn X c)
    (hcy : boundary k c = 0) :
    ∃ cs : ι → Chain (k + 1) E, (∀ i, ChainIn (X ∩ U i) (cs i)) ∧
      (IsSmoothChain c → ∀ i, IsSmoothChain (cs i)) ∧
      ∃ b : Chain (k + 2) E, ChainIn X b ∧ (IsSmoothChain c → IsSmoothChain b) ∧
        boundary (k + 1) b = (∑ i, cs i) - c := by
  obtain ⟨N, cs, hcsU, hsub, hsplit⟩ :=
    chain_split_of_finite_cover hU c (fun s hs t => hXU (hcX s hs t))
  have hdX : ChainIn X ((sdChain (k + 1) E)^[N] c) := chainIn_sdChain_iterate hcX
  refine ⟨cs, fun i s hs t => ⟨fx_chainIn_of_sub (hsub i) hdX s hs t, hcsU i s hs t⟩,
    fun hcS i => fx_isSmoothChain_of_sub (hsub i) (isSmoothChain_sdChain_iterate hcS),
    sdHomIter (k + 1) E N c, chainIn_sdHomIter hcX, fun hcS => isSmoothChain_sdHomIter hcS, ?_⟩
  have h := boundary_sdHomIter N c
  rw [hcy, map_zero, add_zero] at h
  rw [h, hsplit]

end ClaudeFiniteExcision

/-! ## S1 Winding Homology in C* (Subagent A) -/

section P1S1Winding

/-! ### 1. Smooth Positive Clamp -/

/-- Smooth clamp bounded below by `δ / 2`, agreeing with `x` on `[δ, ∞)`. -/
noncomputable def p1_posClamp (δ x : ℝ) : ℝ :=
  (1 - Real.smoothTransition ((x - δ / 2) / (δ / 2))) * (δ / 2) +
    Real.smoothTransition ((x - δ / 2) / (δ / 2)) * x

theorem p1_posClamp_pos {δ : ℝ} (hδ : 0 < δ) (x : ℝ) : δ / 2 ≤ p1_posClamp δ x := by
  unfold p1_posClamp
  set τ : ℝ := Real.smoothTransition ((x - δ / 2) / (δ / 2))
  rcases le_or_gt x (δ / 2) with hx | hx
  · have hnonpos : (x - δ / 2) / (δ / 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (by positivity)
    have hτ : τ = 0 := Real.smoothTransition.zero_of_nonpos hnonpos
    simp [hτ]
  · have h0 : 0 ≤ τ := Real.smoothTransition.nonneg _
    have h1 : τ ≤ 1 := Real.smoothTransition.le_one _
    have h1τ : 0 ≤ 1 - τ := sub_nonneg.mpr h1
    calc
      δ / 2 = (1 - τ) * (δ / 2) + τ * (δ / 2) := by ring
      _ ≤ (1 - τ) * (δ / 2) + τ * x := by gcongr

theorem p1_posClamp_eq {δ : ℝ} (_hδ : 0 < δ) (x : ℝ) (hx : δ ≤ x) :
    p1_posClamp δ x = x := by
  unfold p1_posClamp
  have hge1 : 1 ≤ (x - δ / 2) / (δ / 2) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hτ : Real.smoothTransition ((x - δ / 2) / (δ / 2)) = 1 :=
    Real.smoothTransition.one_of_one_le hge1
  simp [hτ]

theorem p1_contDiff_posClamp {δ : ℝ} (_hδ : 0 < δ) (r : ℕ) :
    ContDiff ℝ r (p1_posClamp δ) := by
  unfold p1_posClamp
  have harg : ContDiff ℝ r (fun x : ℝ => (x - δ / 2) / (δ / 2)) :=
    (contDiff_id.sub contDiff_const).div_const (δ / 2)
  have htr : ContDiff ℝ r (fun x : ℝ => Real.smoothTransition ((x - δ / 2) / (δ / 2))) :=
    (Real.smoothTransition.contDiff (n := (r : ℕ∞))).comp harg
  exact ((contDiff_const.sub htr).mul contDiff_const).add (htr.mul contDiff_id)

/-! ### 2. Standard Unit Circle Loop -/

/-- Standard counterclockwise unit circle 1-simplex in `ℂ`. -/
noncomputable def p1_loop : Simplex 1 ℂ :=
  ⟨fun t => Complex.exp ((2 * Real.pi * t.val 1 : ℝ) * Complex.I), by
    refine Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp ?_).mul continuous_const)
    exact continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val)⟩

theorem p1_isSmoothSimplex_loop : IsSmoothSimplex p1_loop := by
  refine ⟨fun u => Complex.exp ((2 * Real.pi * u 0 : ℝ) * Complex.I), ?_, ?_⟩
  · intro r
    have h1 : ContDiff ℝ r (fun u : Param 1 => (2 * Real.pi * u 0 : ℝ)) :=
      contDiff_const.mul (contDiff_apply ℝ ℝ 0)
    exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp h1).mul contDiff_const)
  · intro t
    rfl

theorem p1_loop_mem_unitCircle (t : BarySimplex 1) : ‖p1_loop t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

lemma p1a_bary0_val (t : BarySimplex 0) : t.val 0 = 1 := by
  simpa using t.property.2

lemma p1a_bary1_sum (t : BarySimplex 1) : t.val 0 + t.val 1 = 1 := by
  simpa [Fin.sum_univ_two] using t.property.2

lemma p1a_bary2_sum (t : BarySimplex 2) : t.val 0 + t.val 1 + t.val 2 = 1 := by
  have h := t.property.2
  rw [Fin.sum_univ_three] at h
  linarith

lemma p1a_map_succAbove_bary0 (i : Fin 2) (t : BarySimplex 0) :
    (_root_.stdSimplex.map i.succAbove t).val 1 = if i = 0 then 1 else 0 := by
  change (FunOnFinite.linearMap ℝ ℝ i.succAbove t.val) 1 = _
  rw [FunOnFinite.linearMap_apply_apply]
  fin_cases i
  · have hfilt : (Finset.univ.filter fun k : Fin 1 => (0 : Fin 2).succAbove k = 1) =
        Finset.univ := by
      ext k; fin_cases k; simp
    change ∑ x ∈ Finset.univ.filter (fun k : Fin 1 => (0 : Fin 2).succAbove k = 1), t.val x = 1
    rw [hfilt, Fin.sum_univ_one]
    exact p1a_bary0_val t
  · change ∑ x ∈ Finset.univ.filter (fun k : Fin 1 => (1 : Fin 2).succAbove k = 1), t.val x = 0
    apply Finset.sum_eq_zero
    intro k hk
    fin_cases k
    simp at hk

theorem p1_boundary_loop : boundary 0 (Finsupp.single p1_loop (1 : ℚ)) = 0 := by
  simp only [boundary, Finsupp.linearCombination_single, one_smul]
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one]
  have hface : simplexFace p1_loop 0 = simplexFace p1_loop 1 := by
    ext t
    change Complex.exp ((2 * Real.pi * (_root_.stdSimplex.map (0 : Fin 2).succAbove t).val 1 : ℝ) *
        Complex.I) =
      Complex.exp ((2 * Real.pi * (_root_.stdSimplex.map (1 : Fin 2).succAbove t).val 1 : ℝ) *
        Complex.I)
    rw [p1a_map_succAbove_bary0, p1a_map_succAbove_bary0]
    simp [Complex.exp_two_pi_mul_I]
  rw [hface]
  simp

/-! ### 3. Smooth Radial Retraction in `ℂ \ {0}` onto `S¹` -/

lemma p1a_chainIn_single {k : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E}
    {s : Simplex k E} (hs : ∀ t, s t ∈ X) (q : ℚ) :
    ChainIn X (Finsupp.single s q) := by
  exact (chain_mem_supported_iff {u : Simplex k E | ∀ t, u t ∈ X} (Finsupp.single s q)).1
    (Finsupp.single_mem_supported ℚ q hs)

lemma p1a_chainIn_add {k : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E}
    {a b : Chain k E} (ha : ChainIn X a) (hb : ChainIn X b) : ChainIn X (a + b) := by
  have ha' := (chain_mem_supported_iff {u : Simplex k E | ∀ t, u t ∈ X} a).2 ha
  have hb' := (chain_mem_supported_iff {u : Simplex k E | ∀ t, u t ∈ X} b).2 hb
  exact (chain_mem_supported_iff {u : Simplex k E | ∀ t, u t ∈ X} (a + b)).1
    (Submodule.add_mem _ ha' hb')

lemma p1a_chainIn_neg {k : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E}
    {a : Chain k E} (ha : ChainIn X a) : ChainIn X (-a) := by
  have ha' := (chain_mem_supported_iff {u : Simplex k E | ∀ t, u t ∈ X} a).2 ha
  exact (chain_mem_supported_iff {u : Simplex k E | ∀ t, u t ∈ X} (-a)).1
    (Submodule.neg_mem _ ha')

lemma p1a_chainIn_smul {k : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E}
    (q : ℚ) {c : Chain k E} (hc : ChainIn X c) : ChainIn X (q • c) := by
  have hc' := (chain_mem_supported_iff {u : Simplex k E | ∀ t, u t ∈ X} c).2 hc
  exact (chain_mem_supported_iff {u : Simplex k E | ∀ t, u t ∈ X} (q • c)).1
    (Submodule.smul_mem _ q hc')

lemma p1a_chainIn_sum_finset {k : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E}
    {ι : Type*} (S : Finset ι) (f : ι → Chain k E) (hf : ∀ i ∈ S, ChainIn X (f i)) :
    ChainIn X (∑ i ∈ S, f i) := by
  have hmem : (∑ i ∈ S, f i) ∈ Finsupp.supported ℚ ℚ {u : Simplex k E | ∀ x, u x ∈ X} := by
    refine Submodule.sum_mem _ fun i hi => ?_
    exact (chain_mem_supported_iff {u : Simplex k E | ∀ x, u x ∈ X} (f i)).2 (hf i hi)
  exact (chain_mem_supported_iff {u : Simplex k E | ∀ x, u x ∈ X} (∑ i ∈ S, f i)).1 hmem

lemma p1a_isSmoothChain_sum_finset {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (S : Finset ι) (f : ι → Chain k E) (hf : ∀ i ∈ S, IsSmoothChain (f i)) :
    IsSmoothChain (∑ i ∈ S, f i) := by
  rw [← mem_smoothChains_iff]
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [mem_smoothChains_iff]
  exact hf i hi

lemma p1a_contDiff_normSq (r : ℕ) : ContDiff ℝ r (Complex.normSq : ℂ → ℝ) := by
  have h : (Complex.normSq : ℂ → ℝ) = fun w =>
      Complex.reCLM w * Complex.reCLM w + Complex.imCLM w * Complex.imCLM w := by
    funext w
    simp [Complex.normSq_apply]
  rw [h]
  exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
    (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)

lemma p1a_exists_normSq_lower_bound {z : Chain 1 ℂ} (hzX : ChainIn {w : ℂ | w ≠ 0} z) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s, z s ≠ 0 → ∀ t : BarySimplex 1, δ ≤ Complex.normSq (s t) := by
  have : CompactSpace (BarySimplex 1) := sdh_compactSpace_barySimplex 1
  by_cases hne : z.support.Nonempty
  · have hs_lb : ∀ s : Simplex 1 ℂ,
        ∃ δs : ℝ, 0 < δs ∧ (s ∈ z.support → ∀ t : BarySimplex 1, δs ≤ Complex.normSq (s t)) := by
      intro s
      by_cases hs : s ∈ z.support
      · have hcont : Continuous (fun t : BarySimplex 1 => Complex.normSq (s t)) :=
          Complex.continuous_normSq.comp s.continuous
        obtain ⟨t₀, _, ht₀⟩ := isCompact_univ.exists_isMinOn
          ⟨_root_.stdSimplex.vertex 0, Set.mem_univ _⟩ hcont.continuousOn
        have hne0 : s t₀ ≠ 0 := hzX s (Finsupp.mem_support_iff.mp hs) t₀
        exact ⟨Complex.normSq (s t₀), Complex.normSq_pos.mpr hne0,
          fun _ t => ht₀ (Set.mem_univ t)⟩
      · exact ⟨1, zero_lt_one, fun h => (hs h).elim⟩
    choose δs hδs_pos hδs_le using hs_lb
    refine ⟨z.support.inf' hne δs, (Finset.lt_inf'_iff hne).2 fun s _ => hδs_pos s, ?_⟩
    intro s hs t
    have hs_mem : s ∈ z.support := Finsupp.mem_support_iff.mpr hs
    exact (Finset.inf'_le δs hs_mem).trans (hδs_le s hs_mem t)
  · exact ⟨1, zero_lt_one, fun s hs => (hne ⟨s, Finsupp.mem_support_iff.mpr hs⟩).elim⟩

noncomputable def p1a_radHFn (δ : ℝ) (p : ℝ × ℂ) : ℂ :=
  (1 - p.1) • p.2 + p.1 • ((1 / Real.sqrt (p1_posClamp δ (Complex.normSq p.2))) • p.2)

lemma p1a_contDiff_radHFn {δ : ℝ} (hδ : 0 < δ) (r : ℕ) :
    ContDiff ℝ r (p1a_radHFn δ) := by
  unfold p1a_radHFn
  have hf1 : ContDiff ℝ r (fun p : ℝ × ℂ => p1_posClamp δ (Complex.normSq p.2)) :=
    (p1_contDiff_posClamp hδ r).comp ((p1a_contDiff_normSq r).comp contDiff_snd)
  have hf1_pos : ∀ p : ℝ × ℂ, 0 < p1_posClamp δ (Complex.normSq p.2) := fun p =>
    lt_of_lt_of_le (by positivity) (p1_posClamp_pos hδ _)
  have hf2 : ContDiff ℝ r (fun p : ℝ × ℂ => Real.sqrt (p1_posClamp δ (Complex.normSq p.2))) := by
    rw [contDiff_iff_contDiffAt]
    intro p
    exact (hf1.contDiffAt).sqrt (hf1_pos p).ne'
  have hf2_ne : ∀ p : ℝ × ℂ, Real.sqrt (p1_posClamp δ (Complex.normSq p.2)) ≠ 0 :=
    fun p => (Real.sqrt_pos.mpr (hf1_pos p)).ne'
  have hf3 : ContDiff ℝ r (fun p : ℝ × ℂ => 1 / Real.sqrt (p1_posClamp δ (Complex.normSq p.2))) :=
    contDiff_const.div hf2 hf2_ne
  exact ((contDiff_const.sub contDiff_fst).smul contDiff_snd).add
    (contDiff_fst.smul (hf3.smul contDiff_snd))

noncomputable def p1a_radH {δ : ℝ} (hδ : 0 < δ) : C(ℝ × ℂ, ℂ) :=
  ⟨p1a_radHFn δ, (p1a_contDiff_radHFn hδ 0).continuous⟩

lemma p1a_radH_zero {δ : ℝ} (hδ : 0 < δ) (w : ℂ) :
    homotopyAt (p1a_radH hδ) 0 w = w := by
  simp [homotopyAt, p1a_radH, p1a_radHFn]

lemma p1a_radH_ne_zero {δ : ℝ} (hδ : 0 < δ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {w : ℂ} (hw : w ≠ 0) :
    p1a_radH hδ (t, w) ≠ 0 := by
  change (1 - t) • w + t • ((1 / Real.sqrt (p1_posClamp δ (Complex.normSq w))) • w) ≠ 0
  have heq : (1 - t) • w + t • ((1 / Real.sqrt (p1_posClamp δ (Complex.normSq w))) • w) =
      ((1 - t) + t / Real.sqrt (p1_posClamp δ (Complex.normSq w))) • w := by
    rw [add_smul, smul_smul, mul_one_div]
  rw [heq]
  have hsqrt_pos : 0 < Real.sqrt (p1_posClamp δ (Complex.normSq w)) :=
    Real.sqrt_pos.mpr (lt_of_lt_of_le (by positivity) (p1_posClamp_pos hδ _))
  have hc_pos : 0 < (1 - t) + t / Real.sqrt (p1_posClamp δ (Complex.normSq w)) := by
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · simp [hsqrt_pos]
    · have h1 : 0 < 1 - t := sub_pos.mpr hlt
      have h2 : 0 ≤ t / Real.sqrt (p1_posClamp δ (Complex.normSq w)) :=
        div_nonneg ht.1 hsqrt_pos.le
      linarith
  exact smul_ne_zero hc_pos.ne' hw

lemma p1a_radH_one_norm {δ : ℝ} (hδ : 0 < δ) {w : ℂ} (hw : δ ≤ Complex.normSq w) :
    ‖homotopyAt (p1a_radH hδ) 1 w‖ = 1 := by
  change ‖(1 - (1 : ℝ)) • w + (1 : ℝ) • ((1 / Real.sqrt (p1_posClamp δ (Complex.normSq w))) • w)‖ = 1
  rw [sub_self, zero_smul, zero_add, one_smul, p1_posClamp_eq hδ _ hw]
  have hns_pos : 0 < Complex.normSq w := hδ.trans_le hw
  have hw_ne : w ≠ 0 := Complex.normSq_pos.mp hns_pos
  have hsqrt : Real.sqrt (Complex.normSq w) = ‖w‖ := by
    rw [Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg w)]
  rw [hsqrt, norm_smul, Real.norm_of_nonneg (by positivity), one_div,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]

lemma p1a_radial_retraction {z : Chain 1 ℂ}
    (hzX : ChainIn {w : ℂ | w ≠ 0} z) (hzS : IsSmoothChain z) (hzC : boundary 0 z = 0) :
    ∃ (zS : Chain 1 ℂ) (a_rad : Chain 2 ℂ),
      ChainIn {w : ℂ | ‖w‖ = 1} zS ∧ IsSmoothChain zS ∧ boundary 0 zS = 0 ∧
      ChainIn {w : ℂ | w ≠ 0} a_rad ∧ IsSmoothChain a_rad ∧ boundary 1 a_rad = zS - z := by
  obtain ⟨δ, hδ, hδ_le⟩ := p1a_exists_normSq_lower_bound hzX
  let H := p1a_radH hδ
  let zS : Chain 1 ℂ := pushChain (homotopyAt H 1) z
  let a_rad : Chain 2 ℂ := prism H z
  have hzX_lb : ChainIn {w : ℂ | δ ≤ Complex.normSq w} z := hδ_le
  have hH1_maps : MapsTo (homotopyAt H 1) {w : ℂ | δ ≤ Complex.normSq w} {w : ℂ | ‖w‖ = 1} :=
    fun _ hw => p1a_radH_one_norm hδ hw
  have hH1_cd : ∀ r : ℕ, ContDiff ℝ r (homotopyAt H 1) := fun r =>
    (p1a_contDiff_radHFn hδ r).comp (contDiff_const.prodMk contDiff_id)
  have hH0_id : pushChain (homotopyAt H 0) z = z := by
    have h0 : homotopyAt H 0 = ContinuousMap.id ℂ := by
      ext w; exact p1a_radH_zero hδ w
    rw [h0, pushChain_id]
  refine ⟨zS, a_rad, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact chainIn_pushChain (homotopyAt H 1) hH1_maps hzX_lb
  · exact isSmoothChain_pushChain hH1_cd hzS
  · rw [boundary_pushChain, hzC, map_zero]
  · exact chainIn_prism H (fun _ ht _ hw => p1a_radH_ne_zero hδ ht hw) hzX
  · exact isSmoothChain_prism (p1a_contDiff_radHFn hδ) hzS
  · rw [boundary_prism_of_isCycle H (by exact hzC : IsCycle z), hH0_id]

/-! ### 4. Angle Lifting & Reduction on `S¹` -/

/-- Affine angle arc simplex in `S¹` from angle `a` to angle `b`. -/
noncomputable def p1a_arc (a b : ℝ) : Simplex 1 ℂ :=
  ⟨fun t => Complex.exp (((t.val 0 * a + t.val 1 * b) : ℝ) * Complex.I), by
    refine Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp ?_).mul continuous_const)
    exact (((continuous_apply 0).comp continuous_subtype_val).mul continuous_const).add
      (((continuous_apply 1).comp continuous_subtype_val).mul continuous_const)⟩

/-- Affine angle triangle simplex in `S¹` with vertex angles `a`, `b`, `c`. -/
noncomputable def p1a_tri (a b c : ℝ) : Simplex 2 ℂ :=
  ⟨fun t => Complex.exp (((t.val 0 * a + t.val 1 * b + t.val 2 * c) : ℝ) * Complex.I), by
    refine Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp ?_).mul continuous_const)
    exact ((((continuous_apply 0).comp continuous_subtype_val).mul continuous_const).add
      (((continuous_apply 1).comp continuous_subtype_val).mul continuous_const)).add
      (((continuous_apply 2).comp continuous_subtype_val).mul continuous_const)⟩

/-- Constant 1-simplex at `w : ℂ`. -/
def p1a_const1 (w : ℂ) : Simplex 1 ℂ :=
  ⟨fun _ => w, continuous_const⟩

lemma p1a_arc_zero_two_pi : p1a_arc 0 (2 * Real.pi) = p1_loop := by
  ext t
  change Complex.exp (((t.val 0 * 0 + t.val 1 * (2 * Real.pi)) : ℝ) * Complex.I) =
    Complex.exp ((2 * Real.pi * t.val 1 : ℝ) * Complex.I)
  ring_nf

lemma p1a_isSmoothSimplex_arc (a b : ℝ) : IsSmoothSimplex (p1a_arc a b) := by
  refine ⟨fun u => Complex.exp ((((1 - u 0) * a + u 0 * b) : ℝ) * Complex.I), ?_, ?_⟩
  · intro r
    have h1 : ContDiff ℝ r (fun u : Param 1 => (1 - u 0) * a + u 0 * b) :=
      ((contDiff_const.sub (contDiff_apply ℝ ℝ 0)).mul contDiff_const).add
        ((contDiff_apply ℝ ℝ 0).mul contDiff_const)
    exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp h1).mul contDiff_const)
  · intro t
    have h0 : 1 - t.val 1 = t.val 0 := by linarith [p1a_bary1_sum t]
    change Complex.exp ((((1 - t.val 1) * a + t.val 1 * b) : ℝ) * Complex.I) = _
    rw [h0]
    rfl

lemma p1a_isSmoothSimplex_tri (a b c : ℝ) : IsSmoothSimplex (p1a_tri a b c) := by
  refine ⟨fun u => Complex.exp ((((1 - u 0 - u 1) * a + u 0 * b + u 1 * c) : ℝ) * Complex.I), ?_, ?_⟩
  · intro r
    have h1 : ContDiff ℝ r (fun u : Param 2 => (1 - u 0 - u 1) * a + u 0 * b + u 1 * c) :=
      ((((contDiff_const.sub (contDiff_apply ℝ ℝ 0)).sub (contDiff_apply ℝ ℝ 1)).mul contDiff_const).add
        ((contDiff_apply ℝ ℝ 0).mul contDiff_const)).add ((contDiff_apply ℝ ℝ 1).mul contDiff_const)
    exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp h1).mul contDiff_const)
  · intro t
    have h0 : 1 - t.val 1 - t.val 2 = t.val 0 := by linarith [p1a_bary2_sum t]
    change Complex.exp ((((1 - t.val 1 - t.val 2) * a + t.val 1 * b + t.val 2 * c) : ℝ) * Complex.I) = _
    rw [h0]
    rfl

lemma p1a_tri_mem_unitCircle (a b c : ℝ) (t : BarySimplex 2) :
    ‖p1a_tri a b c t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

lemma p1a_map_succAbove_bary1 (i : Fin 3) (t : BarySimplex 1) (j : Fin 3) :
    (_root_.stdSimplex.map i.succAbove t).val j =
      ∑ k : Fin 2 with i.succAbove k = j, t.val k := by
  change (FunOnFinite.linearMap ℝ ℝ i.succAbove t.val) j = _
  rw [FunOnFinite.linearMap_apply_apply]

lemma p1a_simplexFace_tri_zero (a b c : ℝ) :
    simplexFace (p1a_tri a b c) 0 = p1a_arc b c := by
  ext t
  change Complex.exp ((((_root_.stdSimplex.map (0 : Fin 3).succAbove t).val 0 * a +
      (_root_.stdSimplex.map (0 : Fin 3).succAbove t).val 1 * b +
      (_root_.stdSimplex.map (0 : Fin 3).succAbove t).val 2 * c) : ℝ) * Complex.I) =
    Complex.exp (((t.val 0 * b + t.val 1 * c) : ℝ) * Complex.I)
  rw [p1a_map_succAbove_bary1, p1a_map_succAbove_bary1, p1a_map_succAbove_bary1]
  have f0 : (Finset.univ.filter fun k : Fin 2 => (0 : Fin 3).succAbove k = 0) = ∅ := by
    ext k; fin_cases k <;> decide
  have f1 : (Finset.univ.filter fun k : Fin 2 => (0 : Fin 3).succAbove k = 1) = {0} := by
    ext k; fin_cases k <;> decide
  have f2 : (Finset.univ.filter fun k : Fin 2 => (0 : Fin 3).succAbove k = 2) = {1} := by
    ext k; fin_cases k <;> decide
  rw [f0, f1, f2]
  simp

lemma p1a_simplexFace_tri_one (a b c : ℝ) :
    simplexFace (p1a_tri a b c) 1 = p1a_arc a c := by
  ext t
  change Complex.exp ((((_root_.stdSimplex.map (1 : Fin 3).succAbove t).val 0 * a +
      (_root_.stdSimplex.map (1 : Fin 3).succAbove t).val 1 * b +
      (_root_.stdSimplex.map (1 : Fin 3).succAbove t).val 2 * c) : ℝ) * Complex.I) =
    Complex.exp (((t.val 0 * a + t.val 1 * c) : ℝ) * Complex.I)
  rw [p1a_map_succAbove_bary1, p1a_map_succAbove_bary1, p1a_map_succAbove_bary1]
  have f0 : (Finset.univ.filter fun k : Fin 2 => (1 : Fin 3).succAbove k = 0) = {0} := by
    ext k; fin_cases k <;> decide
  have f1 : (Finset.univ.filter fun k : Fin 2 => (1 : Fin 3).succAbove k = 1) = ∅ := by
    ext k; fin_cases k <;> decide
  have f2 : (Finset.univ.filter fun k : Fin 2 => (1 : Fin 3).succAbove k = 2) = {1} := by
    ext k; fin_cases k <;> decide
  rw [f0, f1, f2]
  simp

lemma p1a_simplexFace_tri_two (a b c : ℝ) :
    simplexFace (p1a_tri a b c) 2 = p1a_arc a b := by
  ext t
  change Complex.exp ((((_root_.stdSimplex.map (2 : Fin 3).succAbove t).val 0 * a +
      (_root_.stdSimplex.map (2 : Fin 3).succAbove t).val 1 * b +
      (_root_.stdSimplex.map (2 : Fin 3).succAbove t).val 2 * c) : ℝ) * Complex.I) =
    Complex.exp (((t.val 0 * a + t.val 1 * b) : ℝ) * Complex.I)
  rw [p1a_map_succAbove_bary1, p1a_map_succAbove_bary1, p1a_map_succAbove_bary1]
  have f0 : (Finset.univ.filter fun k : Fin 2 => (2 : Fin 3).succAbove k = 0) = {0} := by
    ext k; fin_cases k <;> decide
  have f1 : (Finset.univ.filter fun k : Fin 2 => (2 : Fin 3).succAbove k = 1) = {1} := by
    ext k; fin_cases k <;> decide
  have f2 : (Finset.univ.filter fun k : Fin 2 => (2 : Fin 3).succAbove k = 2) = ∅ := by
    ext k; fin_cases k <;> decide
  rw [f0, f1, f2]
  simp

lemma p1a_boundary_tri (a b c : ℝ) :
    boundary 1 (Finsupp.single (p1a_tri a b c) (1 : ℚ)) =
      Finsupp.single (p1a_arc b c) 1 - Finsupp.single (p1a_arc a c) 1 +
        Finsupp.single (p1a_arc a b) 1 := by
  simp only [boundary, Finsupp.linearCombination_single, one_smul]
  rw [Fin.sum_univ_three]
  simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one, Fin.val_two]
  norm_num only
  rw [p1a_simplexFace_tri_zero, p1a_simplexFace_tri_one, p1a_simplexFace_tri_two,
    Finsupp.single_neg, ← sub_eq_add_neg]

lemma p1a_arc_shift (a b : ℝ) (k : ℤ) :
    p1a_arc (a + 2 * Real.pi * k) (b + 2 * Real.pi * k) = p1a_arc a b := by
  ext t
  change Complex.exp (((t.val 0 * (a + 2 * Real.pi * k) + t.val 1 * (b + 2 * Real.pi * k)) : ℝ) *
      Complex.I) =
    Complex.exp (((t.val 0 * a + t.val 1 * b) : ℝ) * Complex.I)
  have hlin : t.val 0 * (a + 2 * Real.pi * k) + t.val 1 * (b + 2 * Real.pi * k) =
      (t.val 0 * a + t.val 1 * b) + (k : ℝ) * (2 * Real.pi) := by
    calc
      t.val 0 * (a + 2 * Real.pi * k) + t.val 1 * (b + 2 * Real.pi * k)
          = (t.val 0 * a + t.val 1 * b) + (t.val 0 + t.val 1) * (2 * Real.pi * k) := by ring
      _ = (t.val 0 * a + t.val 1 * b) + 1 * (2 * Real.pi * k) := by rw [p1a_bary1_sum t]
      _ = (t.val 0 * a + t.val 1 * b) + (k : ℝ) * (2 * Real.pi) := by ring
  rw [hlin]
  push_cast
  rw [add_mul, Complex.exp_add, mul_assoc, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Linear map sending each 0-simplex `v` to the constant 1-simplex at `v (vertex 0)`. -/
noncomputable def p1a_constEdge : Chain 0 ℂ →ₗ[ℚ] Chain 1 ℂ :=
  Finsupp.linearCombination ℚ (fun v : Simplex 0 ℂ =>
    Finsupp.single (p1a_const1 (v (_root_.stdSimplex.vertex 0))) (1 : ℚ))

/-- Linear map sending each 0-simplex `v` to the arc from `0` to `arg (v (vertex 0))`. -/
noncomputable def p1a_argArc : Chain 0 ℂ →ₗ[ℚ] Chain 1 ℂ :=
  Finsupp.linearCombination ℚ (fun v : Simplex 0 ℂ =>
    Finsupp.single (p1a_arc 0 (Complex.arg (v (_root_.stdSimplex.vertex 0)))) (1 : ℚ))

lemma p1a_bary1_vertex0_val :
    (_root_.stdSimplex.vertex (0 : Fin 2) : BarySimplex 1).val 1 = 0 := by
  change (Pi.single (0 : Fin 2) (1 : ℝ) 1) = 0
  simp

lemma p1a_bary1_vertex1_val :
    (_root_.stdSimplex.vertex (1 : Fin 2) : BarySimplex 1).val 1 = 1 := by
  change (Pi.single (1 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 1 = 1
  simp

lemma p1a_simplexFace_bary1_val0 (s : Simplex 1 ℂ) :
    simplexFace s 0 (_root_.stdSimplex.vertex (0 : Fin 1)) = s (_root_.stdSimplex.vertex 1) := by
  change s (_root_.stdSimplex.map (0 : Fin 2).succAbove (_root_.stdSimplex.vertex (0 : Fin 1))) = _
  congr 1
  ext j
  have h1 : (_root_.stdSimplex.map (0 : Fin 2).succAbove
      (_root_.stdSimplex.vertex (0 : Fin 1) : BarySimplex 0)).val 1 = 1 :=
    p1a_map_succAbove_bary0 0 (_root_.stdSimplex.vertex (0 : Fin 1) : BarySimplex 0)
  have h0 : (_root_.stdSimplex.map (0 : Fin 2).succAbove
      (_root_.stdSimplex.vertex (0 : Fin 1) : BarySimplex 0)).val 0 = 0 := by
    have hs := p1a_bary1_sum (_root_.stdSimplex.map (0 : Fin 2).succAbove
      (_root_.stdSimplex.vertex (0 : Fin 1) : BarySimplex 0))
    linarith
  fin_cases j
  · change (_root_.stdSimplex.map (0 : Fin 2).succAbove
        (_root_.stdSimplex.vertex (0 : Fin 1) : BarySimplex 0)).val 0 =
      (Pi.single (1 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 0
    rw [h0]
    simp
  · change (_root_.stdSimplex.map (0 : Fin 2).succAbove
        (_root_.stdSimplex.vertex (0 : Fin 1) : BarySimplex 0)).val 1 =
      (Pi.single (1 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 1
    rw [h1]
    simp

lemma p1a_simplexFace_bary1_val1 (s : Simplex 1 ℂ) :
    simplexFace s 1 (_root_.stdSimplex.vertex (0 : Fin 1)) = s (_root_.stdSimplex.vertex 0) := by
  change s (_root_.stdSimplex.map (1 : Fin 2).succAbove (_root_.stdSimplex.vertex (0 : Fin 1))) = _
  congr 1
  ext j
  have h1 : (_root_.stdSimplex.map (1 : Fin 2).succAbove
      (_root_.stdSimplex.vertex (0 : Fin 1) : BarySimplex 0)).val 1 = 0 :=
    p1a_map_succAbove_bary0 1 (_root_.stdSimplex.vertex (0 : Fin 1) : BarySimplex 0)
  have h0 : (_root_.stdSimplex.map (1 : Fin 2).succAbove
      (_root_.stdSimplex.vertex (0 : Fin 1) : BarySimplex 0)).val 0 = 1 := by
    have hs := p1a_bary1_sum (_root_.stdSimplex.map (1 : Fin 2).succAbove
      (_root_.stdSimplex.vertex (0 : Fin 1) : BarySimplex 0))
    linarith
  fin_cases j
  · change (_root_.stdSimplex.map (1 : Fin 2).succAbove
        (_root_.stdSimplex.vertex (0 : Fin 1) : BarySimplex 0)).val 0 =
      (Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 0
    rw [h0]
    simp
  · change (_root_.stdSimplex.map (1 : Fin 2).succAbove
        (_root_.stdSimplex.vertex (0 : Fin 1) : BarySimplex 0)).val 1 =
      (Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 1
    rw [h1]
    simp

lemma p1a_constEdge_boundary_single (s : Simplex 1 ℂ) :
    p1a_constEdge (boundary 0 (Finsupp.single s (1 : ℚ))) =
      Finsupp.single (p1a_const1 (s (_root_.stdSimplex.vertex 1))) 1 -
        Finsupp.single (p1a_const1 (s (_root_.stdSimplex.vertex 0))) 1 := by
  simp only [boundary, Finsupp.linearCombination_single, one_smul]
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one, Finsupp.single_neg,
    ← sub_eq_add_neg, map_sub, p1a_constEdge, Finsupp.linearCombination_single, one_smul,
    p1a_simplexFace_bary1_val0, p1a_simplexFace_bary1_val1]

lemma p1a_argArc_boundary_single (s : Simplex 1 ℂ) :
    p1a_argArc (boundary 0 (Finsupp.single s (1 : ℚ))) =
      Finsupp.single (p1a_arc 0 (Complex.arg (s (_root_.stdSimplex.vertex 1)))) 1 -
        Finsupp.single (p1a_arc 0 (Complex.arg (s (_root_.stdSimplex.vertex 0)))) 1 := by
  simp only [boundary, Finsupp.linearCombination_single, one_smul]
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one, Finsupp.single_neg,
    ← sub_eq_add_neg, map_sub, p1a_argArc, Finsupp.linearCombination_single, one_smul,
    p1a_simplexFace_bary1_val0, p1a_simplexFace_bary1_val1]

lemma p1a_exists_angle_lift {s : Simplex 1 ℂ} (hsS : IsSmoothSimplex s)
    (hs1 : ∀ t, ‖s t‖ = 1) :
    ∃ θ : ℝ → ℝ,
      (∀ r : ℕ, ContDiff ℝ r θ) ∧
      ∀ t : BarySimplex 1, Complex.exp ((θ (t.val 1) : ℂ) * Complex.I) = s t := by
  obtain ⟨g, hg_cd, hgs⟩ := hsS
  let γ : ℝ → ℂ := fun u => g (fun _ => u)
  have hγ_cd : ∀ r : ℕ, ContDiff ℝ r γ := fun r =>
    (hg_cd r).comp (contDiff_pi.2 fun _ => contDiff_id)
  have hγ_bary : ∀ t : BarySimplex 1, γ (t.val 1) = s t := fun t => by
    have hfun : (fun _ : Fin 1 => t.val 1) = fun i : Fin 1 => t.val i.succ := by
      funext i; fin_cases i; rfl
    dsimp only [γ]
    rw [hfun, hgs]
  have hγ_norm : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖γ u‖ = 1 := fun u hu => by
    have hu_std : (fun _ : Fin 1 => u) ∈ stdSimplex 1 := ⟨fun _ => hu.1, by simpa using hu.2⟩
    have htu : (toBary (fun _ => u) hu_std).val 1 = u := rfl
    rw [← htu, hγ_bary]
    exact hs1 _
  let integrand : ℝ → ℝ :=
    fun x => (deriv γ x * star (γ x)).im / p1_posClamp (1 / 2) (Complex.normSq (γ x))
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hint_cd : ∀ r : ℕ, ContDiff ℝ r integrand := fun r => by
    have hd : ContDiff ℝ r (deriv γ) := (hγ_cd (r + 1)).deriv'
    have hst : ContDiff ℝ r (fun x => star (γ x)) := Complex.conjCLE.contDiff.comp (hγ_cd r)
    have hnum : ContDiff ℝ r (fun x => (deriv γ x * star (γ x)).im) :=
      Complex.imCLM.contDiff.comp (hd.mul hst)
    have hden : ContDiff ℝ r (fun x => p1_posClamp (1 / 2) (Complex.normSq (γ x))) :=
      (p1_contDiff_posClamp hhalf r).comp ((p1a_contDiff_normSq r).comp (hγ_cd r))
    have hne : ∀ x : ℝ, p1_posClamp (1 / 2) (Complex.normSq (γ x)) ≠ 0 := fun x =>
      (lt_of_lt_of_le (by norm_num) (p1_posClamp_pos hhalf _)).ne'
    exact hnum.div hden hne
  have hint_cont : Continuous integrand := (hint_cd 0).continuous
  let θ : ℝ → ℝ := fun u => Complex.arg (γ 0) + ∫ x in (0 : ℝ)..u, integrand x
  have hθ_hasDeriv : ∀ u : ℝ, HasDerivAt θ (integrand u) u := fun u => by
    have h := intervalIntegral.integral_hasDerivAt_right
      (hint_cont.intervalIntegrable 0 u) (hint_cont.stronglyMeasurableAtFilter _ _)
      hint_cont.continuousAt
    simpa [θ] using h.const_add (Complex.arg (γ 0))
  have hθ_diff : Differentiable ℝ θ := fun u => (hθ_hasDeriv u).differentiableAt
  have hθ_deriv : deriv θ = integrand := funext fun u => (hθ_hasDeriv u).deriv
  have hθ_cd : ∀ r : ℕ, ContDiff ℝ r θ := fun r => by
    induction r with
    | zero => exact contDiff_zero.mpr hθ_diff.continuous
    | succ r _ =>
      rw [show ((r + 1 : ℕ) : WithTop ℕ∞) = (r : WithTop ℕ∞) + 1 from rfl, contDiff_succ_iff_deriv]
      refine ⟨hθ_diff, by simp, ?_⟩
      rw [hθ_deriv]
      exact hint_cd r
  let φ : ℝ → ℂ := fun u => γ u * Complex.exp (-((θ u : ℂ) * Complex.I))
  have hφ_zero : φ 0 = 1 := by
    have hθ0 : θ 0 = Complex.arg (γ 0) := by simp [θ]
    have hn0 : ‖γ 0‖ = 1 := hγ_norm 0 ⟨le_rfl, zero_le_one⟩
    have hexp0 : Complex.exp ((θ 0 : ℂ) * Complex.I) = γ 0 := by
      rw [hθ0]
      have h := Complex.norm_mul_exp_arg_mul_I (γ 0)
      rw [hn0] at h
      simpa using h
    dsimp only [φ]
    conv_lhs => rw [← hexp0]
    rw [← Complex.exp_add]
    simp
  have hφ_deriv : ∀ u ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ 0 u := fun u hu => by
    have hN_const : EqOn (fun x : ℝ => Complex.normSq (γ x)) (fun _ => (1 : ℝ)) (Set.Icc 0 1) := by
      intro x hx
      dsimp only
      rw [Complex.normSq_eq_norm_sq, hγ_norm x hx, one_pow]
    have hγ_d : HasDerivAt γ (deriv γ u) u := ((hγ_cd 1).differentiable one_ne_zero u).hasDerivAt
    have hre_d : HasDerivAt (fun x => (γ x).re) (deriv γ u).re u :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt u hγ_d
    have him_d : HasDerivAt (fun x => (γ x).im) (deriv γ u).im u :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt u hγ_d
    have hns_d : HasDerivWithinAt (fun x => Complex.normSq (γ x))
        ((deriv γ u).re * (γ u).re + (γ u).re * (deriv γ u).re +
          ((deriv γ u).im * (γ u).im + (γ u).im * (deriv γ u).im)) (Set.Icc 0 1) u := by
      have hsq := (hre_d.mul hre_d).add (him_d.mul him_d)
      have hns_eq : (fun x => Complex.normSq (γ x)) =
          fun x => (γ x).re * (γ x).re + (γ x).im * (γ x).im := by
        funext x; simp [Complex.normSq_apply]
      rw [hns_eq]
      exact hsq.hasDerivWithinAt
    have h1_d : HasDerivWithinAt (fun _ : ℝ => (1 : ℝ)) 0 (Set.Icc 0 1) u :=
      hasDerivWithinAt_const u (Set.Icc 0 1) (1 : ℝ)
    have hre_zero_sum : (deriv γ u).re * (γ u).re + (γ u).re * (deriv γ u).re +
        ((deriv γ u).im * (γ u).im + (γ u).im * (deriv γ u).im) = 0 := by
      have hd1 := hns_d.derivWithin (uniqueDiffOn_Icc zero_lt_one u hu)
      have hd2 := h1_d.derivWithin (uniqueDiffOn_Icc zero_lt_one u hu)
      have hdw : derivWithin (fun x => Complex.normSq (γ x)) (Set.Icc 0 1) u =
          derivWithin (fun _ : ℝ => (1 : ℝ)) (Set.Icc 0 1) u :=
        derivWithin_congr hN_const (hN_const hu)
      rw [← hd1, hdw, hd2]
    have hre_zero : (deriv γ u * star (γ u)).re = 0 := by
      simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, mul_neg,
        sub_neg_eq_add]
      linarith
    have hns1 : Complex.normSq (γ u) = 1 := hN_const hu
    have hint_u : integrand u = (deriv γ u * star (γ u)).im := by
      dsimp only [integrand]
      rw [hns1, p1_posClamp_eq hhalf 1 (by norm_num), div_one]
    have hprod_eq : deriv γ u * star (γ u) = (integrand u : ℂ) * Complex.I := by
      apply Complex.ext
      · rw [hre_zero]
        simp
      · rw [hint_u]
        simp
    have hstar_mul : star (γ u) * γ u = 1 := by
      apply Complex.ext
      · simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, neg_mul,
          sub_neg_eq_add, Complex.one_re]
        simpa [Complex.normSq_apply, mul_comm] using hns1
      · simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im, neg_mul,
          Complex.one_im]
        ring
    have hderiv_γ_u : deriv γ u = γ u * ((integrand u : ℂ) * Complex.I) := by
      calc
        deriv γ u = deriv γ u * (1 : ℂ) := (mul_one _).symm
        _ = deriv γ u * (star (γ u) * γ u) := by rw [hstar_mul]
        _ = (deriv γ u * star (γ u)) * γ u := (mul_assoc _ _ _).symm
        _ = ((integrand u : ℂ) * Complex.I) * γ u := by rw [hprod_eq]
        _ = γ u * ((integrand u : ℂ) * Complex.I) := mul_comm _ _
    have hexp_d : HasDerivAt (fun x => Complex.exp (-((θ x : ℂ) * Complex.I)))
        (Complex.exp (-((θ u : ℂ) * Complex.I)) * (-((integrand u : ℂ) * Complex.I))) u := by
      have h1 : HasDerivAt (fun x => -((θ x : ℂ) * Complex.I)) (-((integrand u : ℂ) * Complex.I)) u :=
        ((hθ_hasDeriv u).ofReal_comp.mul_const Complex.I).neg
      exact h1.cexp
    have hmul_d : HasDerivAt φ
        (deriv γ u * Complex.exp (-((θ u : ℂ) * Complex.I)) +
          γ u * (Complex.exp (-((θ u : ℂ) * Complex.I)) * (-((integrand u : ℂ) * Complex.I)))) u :=
      hγ_d.mul hexp_d
    convert hmul_d using 1
    rw [hderiv_γ_u]
    ring
  have hφ_diff : DifferentiableOn ℝ φ (Set.Icc 0 1) := fun u hu =>
    (hφ_deriv u hu).differentiableAt.differentiableWithinAt
  have hφ_fderiv : ∀ u ∈ Set.Icc (0 : ℝ) 1, fderivWithin ℝ φ (Set.Icc 0 1) u = 0 := fun u hu => by
    rw [(hφ_deriv u hu).differentiableAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one u hu),
      (hφ_deriv u hu).hasFDerivAt.fderiv]
    simp
  have hφ_eq_one : ∀ u ∈ Set.Icc (0 : ℝ) 1, φ u = 1 := fun u hu => by
    have h := (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero hφ_diff hφ_fderiv hu
      ⟨le_rfl, zero_le_one⟩
    exact h.trans hφ_zero
  refine ⟨θ, hθ_cd, fun t => ?_⟩
  have ht1 : t.val 1 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨t.property.1 1, by linarith [t.property.1 0, p1a_bary1_sum t]⟩
  have hφt := hφ_eq_one (t.val 1) ht1
  have hexp_mul : γ (t.val 1) = Complex.exp ((θ (t.val 1) : ℂ) * Complex.I) := by
    calc
      γ (t.val 1) = γ (t.val 1) * (Complex.exp (-((θ (t.val 1) : ℂ) * Complex.I)) *
          Complex.exp ((θ (t.val 1) : ℂ) * Complex.I)) := by
            rw [← Complex.exp_add]; simp
      _ = φ (t.val 1) * Complex.exp ((θ (t.val 1) : ℂ) * Complex.I) := (mul_assoc _ _ _).symm
      _ = 1 * Complex.exp ((θ (t.val 1) : ℂ) * Complex.I) := by rw [hφt]
      _ = Complex.exp ((θ (t.val 1) : ℂ) * Complex.I) := one_mul _
  rw [← hγ_bary t, hexp_mul]

lemma p1a_homotopy_to_arc {s : Simplex 1 ℂ} (hsS : IsSmoothSimplex s) (hs1 : ∀ t, ‖s t‖ = 1) :
    ∃ (a b : ℝ) (c : Chain 2 ℂ),
      Complex.exp ((a : ℂ) * Complex.I) = s (_root_.stdSimplex.vertex 0) ∧
      Complex.exp ((b : ℂ) * Complex.I) = s (_root_.stdSimplex.vertex 1) ∧
      ChainIn {w : ℂ | ‖w‖ = 1} c ∧ IsSmoothChain c ∧
      boundary 1 c =
        Finsupp.single (p1a_arc a b) 1 - Finsupp.single s 1 -
          p1a_constEdge (boundary 0 (Finsupp.single s 1)) := by
  obtain ⟨θ, hθ_cd, hθ_eq⟩ := p1a_exists_angle_lift hsS hs1
  let H : C(ℝ × BarySimplex 1, ℂ) :=
    ⟨fun p => Complex.exp ((((1 - p.1) * θ (p.2.val 1) +
        p.1 * ((1 - p.2.val 1) * θ 0 + p.2.val 1 * θ 1)) : ℝ) * Complex.I),
      by
        have hθ_cont : Continuous θ := (hθ_cd 0).continuous
        have hp2 : Continuous (fun p : ℝ × BarySimplex 1 => p.2.val 1) :=
          (continuous_apply 1).comp (continuous_subtype_val.comp continuous_snd)
        refine Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp ?_).mul continuous_const)
        exact ((continuous_const.sub continuous_fst).mul (hθ_cont.comp hp2)).add
          (continuous_fst.mul (((continuous_const.sub hp2).mul continuous_const).add
            (hp2.mul continuous_const)))⟩
  let id1 : Simplex 1 (BarySimplex 1) := ContinuousMap.id (BarySimplex 1)
  let c : Chain 2 ℂ := prism H (Finsupp.single id1 (1 : ℚ))
  have ha : Complex.exp ((θ 0 : ℂ) * Complex.I) = s (_root_.stdSimplex.vertex 0) := by
    have h := hθ_eq (_root_.stdSimplex.vertex 0)
    rwa [p1a_bary1_vertex0_val] at h
  have hb : Complex.exp ((θ 1 : ℂ) * Complex.I) = s (_root_.stdSimplex.vertex 1) := by
    have h := hθ_eq (_root_.stdSimplex.vertex 1)
    rwa [p1a_bary1_vertex1_val] at h
  have hc_in : ChainIn {w : ℂ | ‖w‖ = 1} c := by
    refine chainIn_prism H ?_ (fun _ _ _ => Set.mem_univ _)
    intro _ _ _ _
    change ‖Complex.exp _‖ = 1
    exact Complex.norm_exp_ofReal_mul_I _
  have hc_sm : IsSmoothChain c := by
    rw [← mem_smoothChains_iff]
    dsimp only [c]
    rw [prism_single]
    refine Submodule.sum_mem _ fun p _ => Finsupp.single_mem_supported ℚ _ ?_
    refine ⟨fun u => Complex.exp ((((1 - prismTimeAff 1 p u) * θ (prismSpaceAff 1 p u 0) +
        prismTimeAff 1 p u * ((1 - prismSpaceAff 1 p u 0) * θ 0 +
          prismSpaceAff 1 p u 0 * θ 1)) : ℝ) * Complex.I), ?_, ?_⟩
    · intro r
      have ht_cd : ContDiff ℝ r (prismTimeAff 1 p) := contDiff_prismTimeAff 1 p r
      have hs_cd : ContDiff ℝ r (fun u : Param 2 => prismSpaceAff 1 p u 0) :=
        (contDiff_apply ℝ ℝ 0).comp (contDiff_prismSpaceAff 1 p r)
      have hθs_cd : ContDiff ℝ r (fun u : Param 2 => θ (prismSpaceAff 1 p u 0)) :=
        (hθ_cd r).comp hs_cd
      have hang_cd : ContDiff ℝ r (fun u : Param 2 =>
          (1 - prismTimeAff 1 p u) * θ (prismSpaceAff 1 p u 0) +
            prismTimeAff 1 p u * ((1 - prismSpaceAff 1 p u 0) * θ 0 +
              prismSpaceAff 1 p u 0 * θ 1)) :=
        ((contDiff_const.sub ht_cd).mul hθs_cd).add
          (ht_cd.mul (((contDiff_const.sub hs_cd).mul contDiff_const).add (hs_cd.mul contDiff_const)))
      exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp hang_cd).mul contDiff_const)
    · intro t
      change Complex.exp ((((1 - prismTimeAff 1 p (fun l => t.val l.succ)) *
            θ (prismSpaceAff 1 p (fun l => t.val l.succ) 0) +
          prismTimeAff 1 p (fun l => t.val l.succ) *
            ((1 - prismSpaceAff 1 p (fun l => t.val l.succ) 0) * θ 0 +
              prismSpaceAff 1 p (fun l => t.val l.succ) 0 * θ 1)) : ℝ) * Complex.I) =
        H (prismTime 1 p t, prismSpace 1 p t)
      rw [prismTimeAff_bary, prismSpaceAff_bary]
      rfl
  have h1 : pushChain (homotopyAt H 1) (Finsupp.single id1 (1 : ℚ)) =
      Finsupp.single (p1a_arc (θ 0) (θ 1)) 1 := by
    rw [pushChain_single]
    congr 1
    ext t
    change Complex.exp ((((1 - (1 : ℝ)) * θ (t.val 1) +
        (1 : ℝ) * ((1 - t.val 1) * θ 0 + t.val 1 * θ 1)) : ℝ) * Complex.I) =
      Complex.exp (((t.val 0 * θ 0 + t.val 1 * θ 1) : ℝ) * Complex.I)
    have h0 : 1 - t.val 1 = t.val 0 := by linarith [p1a_bary1_sum t]
    have hlin : (1 - (1 : ℝ)) * θ (t.val 1) +
        (1 : ℝ) * ((1 - t.val 1) * θ 0 + t.val 1 * θ 1) = t.val 0 * θ 0 + t.val 1 * θ 1 := by
      rw [← h0]; ring
    rw [hlin]
  have h0 : pushChain (homotopyAt H 0) (Finsupp.single id1 (1 : ℚ)) =
      Finsupp.single s 1 := by
    rw [pushChain_single]
    congr 1
    ext t
    change Complex.exp ((((1 - (0 : ℝ)) * θ (t.val 1) +
        (0 : ℝ) * ((1 - t.val 1) * θ 0 + t.val 1 * θ 1)) : ℝ) * Complex.I) = s t
    have hlin : (1 - (0 : ℝ)) * θ (t.val 1) +
        (0 : ℝ) * ((1 - t.val 1) * θ 0 + t.val 1 * θ 1) = θ (t.val 1) := by ring
    rw [hlin, hθ_eq t]
  have hPbd : prism H (boundary 0 (Finsupp.single id1 (1 : ℚ))) =
      p1a_constEdge (boundary 0 (Finsupp.single s 1)) := by
    rw [p1a_constEdge_boundary_single]
    have hbd_id : boundary 0 (Finsupp.single id1 (1 : ℚ)) =
        Finsupp.single (simplexFace id1 0) 1 - Finsupp.single (simplexFace id1 1) 1 := by
      simp only [boundary, Finsupp.linearCombination_single, one_smul]
      rw [Fin.sum_univ_two]
      simp [Finsupp.single_neg, ← sub_eq_add_neg]
    rw [hbd_id, map_sub, prism_single, prism_single, Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero]
    have hf0 : prismSimplex H (simplexFace id1 0) 0 =
        p1a_const1 (s (_root_.stdSimplex.vertex 1)) := by
      ext t
      have hv1 : (simplexFace id1 0 (prismSpace 0 0 t)).val 1 = 1 :=
        p1a_map_succAbove_bary0 0 (prismSpace 0 0 t)
      change H (prismTime 0 0 t, simplexFace id1 0 (prismSpace 0 0 t)) =
        s (_root_.stdSimplex.vertex 1)
      dsimp only [H, ContinuousMap.coe_mk]
      rw [hv1]
      have hlin : (1 - prismTime 0 0 t) * θ 1 +
          prismTime 0 0 t * ((1 - 1) * θ 0 + 1 * θ 1) = θ 1 := by ring
      rw [hlin, hb]
    have hf1 : prismSimplex H (simplexFace id1 1) 0 =
        p1a_const1 (s (_root_.stdSimplex.vertex 0)) := by
      ext t
      have hv0 : (simplexFace id1 1 (prismSpace 0 0 t)).val 1 = 0 :=
        p1a_map_succAbove_bary0 1 (prismSpace 0 0 t)
      change H (prismTime 0 0 t, simplexFace id1 1 (prismSpace 0 0 t)) =
        s (_root_.stdSimplex.vertex 0)
      dsimp only [H, ContinuousMap.coe_mk]
      rw [hv0]
      have hlin : (1 - prismTime 0 0 t) * θ 0 +
          prismTime 0 0 t * ((1 - 0) * θ 0 + 0 * θ 1) = θ 0 := by ring
      rw [hlin, ha]
    rw [hf0, hf1]
  have htot := boundary_prism_add_prism_boundary H (Finsupp.single id1 (1 : ℚ))
  rw [h1, h0, hPbd] at htot
  refine ⟨θ 0, θ 1, c, ha, hb, hc_in, hc_sm, ?_⟩
  exact eq_sub_of_add_eq htot

lemma p1a_arc_zero_two_pi_mul_nat (n : ℕ) :
    ∃ c : Chain 2 ℂ, ChainIn {w : ℂ | ‖w‖ = 1} c ∧ IsSmoothChain c ∧
      boundary 1 c =
        Finsupp.single (p1a_arc 0 (2 * Real.pi * (n : ℤ))) 1 -
          ((n : ℤ) : ℚ) • Finsupp.single p1_loop 1 := by
  induction n with
  | zero =>
    refine ⟨Finsupp.single (p1a_tri 0 0 0) (1 : ℚ), ?_, ?_, ?_⟩
    · exact p1a_chainIn_single (p1a_tri_mem_unitCircle 0 0 0) 1
    · exact isSmoothChain_single (p1a_isSmoothSimplex_tri 0 0 0) 1
    · rw [p1a_boundary_tri]
      simp
  | succ n ih =>
    obtain ⟨c, hc_in, hc_sm, hc_bd⟩ := ih
    let tri := p1a_tri 0 (2 * Real.pi * (n : ℤ)) (2 * Real.pi * ((n + 1 : ℕ) : ℤ))
    refine ⟨c - Finsupp.single tri (1 : ℚ), ?_, ?_, ?_⟩
    · exact cs_chainIn_sub hc_in (p1a_chainIn_single (p1a_tri_mem_unitCircle _ _ _) 1)
    · exact isSmoothChain_sub hc_sm (isSmoothChain_single (p1a_isSmoothSimplex_tri _ _ _) 1)
    · have htri : boundary 1 (Finsupp.single tri (1 : ℚ)) =
          Finsupp.single p1_loop 1 -
            Finsupp.single (p1a_arc 0 (2 * Real.pi * ((n + 1 : ℕ) : ℤ))) 1 +
            Finsupp.single (p1a_arc 0 (2 * Real.pi * (n : ℤ))) 1 := by
        rw [p1a_boundary_tri]
        have hstep : p1a_arc (2 * Real.pi * (n : ℤ)) (2 * Real.pi * ((n + 1 : ℕ) : ℤ)) = p1_loop := by
          have hsh := p1a_arc_shift 0 (2 * Real.pi) (n : ℤ)
          rw [zero_add] at hsh
          have h2 : 2 * Real.pi + 2 * Real.pi * (n : ℤ) = 2 * Real.pi * ((n + 1 : ℕ) : ℤ) := by
            push_cast; ring
          rw [h2] at hsh
          exact hsh.trans p1a_arc_zero_two_pi
        rw [hstep]
      rw [map_sub, hc_bd, htri]
      have hsmul : (((n + 1 : ℕ) : ℤ) : ℚ) • Finsupp.single p1_loop (1 : ℚ) =
          ((n : ℤ) : ℚ) • Finsupp.single p1_loop (1 : ℚ) + Finsupp.single p1_loop (1 : ℚ) := by
        push_cast
        rw [add_smul, one_smul]
      rw [hsmul]
      abel

lemma p1a_arc_zero_two_pi_mul_neg_nat (n : ℕ) :
    ∃ c : Chain 2 ℂ, ChainIn {w : ℂ | ‖w‖ = 1} c ∧ IsSmoothChain c ∧
      boundary 1 c =
        Finsupp.single (p1a_arc 0 (2 * Real.pi * (-(n : ℤ)))) 1 -
          ((-(n : ℤ) : ℤ) : ℚ) • Finsupp.single p1_loop 1 := by
  induction n with
  | zero =>
    simpa using p1a_arc_zero_two_pi_mul_nat 0
  | succ n ih =>
    obtain ⟨c, hc_in, hc_sm, hc_bd⟩ := ih
    let tri := p1a_tri 0 (2 * Real.pi * (-((n + 1 : ℕ) : ℤ))) (2 * Real.pi * (-(n : ℤ)))
    refine ⟨c + Finsupp.single tri (1 : ℚ), ?_, ?_, ?_⟩
    · exact p1a_chainIn_add hc_in (p1a_chainIn_single (p1a_tri_mem_unitCircle _ _ _) 1)
    · exact isSmoothChain_add hc_sm (isSmoothChain_single (p1a_isSmoothSimplex_tri _ _ _) 1)
    · have htri : boundary 1 (Finsupp.single tri (1 : ℚ)) =
          Finsupp.single p1_loop 1 -
            Finsupp.single (p1a_arc 0 (2 * Real.pi * (-(n : ℤ)))) 1 +
            Finsupp.single (p1a_arc 0 (2 * Real.pi * (-((n + 1 : ℕ) : ℤ)))) 1 := by
        rw [p1a_boundary_tri]
        have hstep : p1a_arc (2 * Real.pi * (-((n + 1 : ℕ) : ℤ))) (2 * Real.pi * (-(n : ℤ))) =
            p1_loop := by
          have hsh := p1a_arc_shift 0 (2 * Real.pi) (-((n + 1 : ℕ) : ℤ))
          rw [zero_add] at hsh
          push_cast at hsh ⊢
          have h2 : 2 * Real.pi + 2 * Real.pi * -((n : ℝ) + 1) = 2 * Real.pi * -(n : ℝ) := by ring
          rw [h2] at hsh
          exact hsh.trans p1a_arc_zero_two_pi
        rw [hstep]
      rw [map_add, hc_bd, htri]
      have hsmul : ((-((n + 1 : ℕ) : ℤ) : ℤ) : ℚ) • Finsupp.single p1_loop (1 : ℚ) =
          ((-(n : ℤ) : ℤ) : ℚ) • Finsupp.single p1_loop (1 : ℚ) - Finsupp.single p1_loop (1 : ℚ) := by
        push_cast
        rw [neg_add, ← sub_eq_add_neg, sub_smul, one_smul]
      rw [hsmul]
      abel

lemma p1a_arc_zero_two_pi_mul_int (m : ℤ) :
    ∃ c : Chain 2 ℂ, ChainIn {w : ℂ | ‖w‖ = 1} c ∧ IsSmoothChain c ∧
      boundary 1 c =
        Finsupp.single (p1a_arc 0 (2 * Real.pi * m)) 1 - (m : ℚ) • Finsupp.single p1_loop 1 := by
  cases m with
  | ofNat n => exact p1a_arc_zero_two_pi_mul_nat n
  | negSucc n =>
    simpa [Int.negSucc_eq] using p1a_arc_zero_two_pi_mul_neg_nat (n + 1)

lemma p1a_arc_homologous_loop {a b : ℝ} {v₀ v₁ : ℂ}
    (hv₀ : ‖v₀‖ = 1) (hv₁ : ‖v₁‖ = 1)
    (ha : Complex.exp ((a : ℂ) * Complex.I) = v₀)
    (hb : Complex.exp ((b : ℂ) * Complex.I) = v₁) :
    ∃ (m : ℤ) (c : Chain 2 ℂ),
      ChainIn {w : ℂ | ‖w‖ = 1} c ∧ IsSmoothChain c ∧
      boundary 1 c =
        Finsupp.single (p1a_arc a b) 1 -
          (Finsupp.single (p1a_arc 0 (Complex.arg v₁)) 1 -
            Finsupp.single (p1a_arc 0 (Complex.arg v₀)) 1 +
            (m : ℚ) • Finsupp.single p1_loop 1) := by
  have harg₀ : Complex.exp ((Complex.arg v₀ : ℂ) * Complex.I) = v₀ := by
    have h := Complex.norm_mul_exp_arg_mul_I v₀
    rw [hv₀] at h
    simpa using h
  have harg₁ : Complex.exp ((Complex.arg v₁ : ℂ) * Complex.I) = v₁ := by
    have h := Complex.norm_mul_exp_arg_mul_I v₁
    rw [hv₁] at h
    simpa using h
  obtain ⟨k₀, hk₀⟩ := Complex.exp_eq_exp_iff_exists_int.1 (ha.trans harg₀.symm)
  obtain ⟨k₁, hk₁⟩ := Complex.exp_eq_exp_iff_exists_int.1 (hb.trans harg₁.symm)
  have ha_eq : a = Complex.arg v₀ + 2 * Real.pi * k₀ := by
    have him := congrArg Complex.im hk₀
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
      Complex.I_re, mul_zero, add_zero, Complex.add_im, Complex.intCast_im,
      Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero,
      Complex.intCast_re] at him
    linarith
  have hb_eq : b = Complex.arg v₁ + 2 * Real.pi * k₁ := by
    have him := congrArg Complex.im hk₁
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
      Complex.I_re, mul_zero, add_zero, Complex.add_im, Complex.intCast_im,
      Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero,
      Complex.intCast_re] at him
    linarith
  let α₀ : ℝ := Complex.arg v₀
  let α₁ : ℝ := Complex.arg v₁
  let m : ℤ := k₁ - k₀
  have harc_eq : p1a_arc a b = p1a_arc α₀ (α₁ + 2 * Real.pi * m) := by
    have hsh := p1a_arc_shift α₀ (α₁ + 2 * Real.pi * m) k₀
    have ha' : α₀ + 2 * Real.pi * k₀ = a := ha_eq.symm
    have hb' : α₁ + 2 * Real.pi * m + 2 * Real.pi * k₀ = b := by
      dsimp only [m]
      rw [hb_eq]
      push_cast; ring
    rw [ha', hb'] at hsh
    exact hsh
  let tri₁ := p1a_tri 0 α₀ (α₁ + 2 * Real.pi * m)
  let tri₂ := p1a_tri 0 (2 * Real.pi * m) (α₁ + 2 * Real.pi * m)
  obtain ⟨cm, hcm_in, hcm_sm, hcm_bd⟩ := p1a_arc_zero_two_pi_mul_int m
  refine ⟨m, Finsupp.single tri₁ 1 - Finsupp.single tri₂ 1 + cm, ?_, ?_, ?_⟩
  · exact p1a_chainIn_add
      (cs_chainIn_sub (p1a_chainIn_single (p1a_tri_mem_unitCircle _ _ _) 1)
        (p1a_chainIn_single (p1a_tri_mem_unitCircle _ _ _) 1))
      hcm_in
  · exact isSmoothChain_add
      (isSmoothChain_sub (isSmoothChain_single (p1a_isSmoothSimplex_tri _ _ _) 1)
        (isSmoothChain_single (p1a_isSmoothSimplex_tri _ _ _) 1))
      hcm_sm
  · have htri2_face : p1a_arc (2 * Real.pi * m) (α₁ + 2 * Real.pi * m) = p1a_arc 0 α₁ := by
      simpa [zero_add] using p1a_arc_shift 0 α₁ m
    rw [map_add, map_sub, p1a_boundary_tri, p1a_boundary_tri, htri2_face, hcm_bd, harc_eq]
    abel

lemma p1a_unitCircle_cycle1_homologous_loop {z : Chain 1 ℂ}
    (hz1 : ChainIn {w : ℂ | ‖w‖ = 1} z) (hzS : IsSmoothChain z) (hzC : boundary 0 z = 0) :
    ∃ (q : ℚ) (a : Chain 2 ℂ),
      ChainIn {w : ℂ | ‖w‖ = 1} a ∧ IsSmoothChain a ∧
      boundary 1 a = z - q • Finsupp.single p1_loop (1 : ℚ) := by
  have hs_step : ∀ s : Simplex 1 ℂ, s ∈ z.support →
      ∃ (m : ℤ) (b : Chain 2 ℂ),
        ChainIn {w : ℂ | ‖w‖ = 1} b ∧ IsSmoothChain b ∧
        boundary 1 b =
          Finsupp.single s 1 + p1a_constEdge (boundary 0 (Finsupp.single s 1)) -
            (p1a_argArc (boundary 0 (Finsupp.single s 1)) +
              (m : ℚ) • Finsupp.single p1_loop 1) := by
    intro s hs
    have hsm : IsSmoothSimplex s := hzS s (Finsupp.mem_support_iff.mp hs)
    have hs1 : ∀ t, ‖s t‖ = 1 := fun t => hz1 s (Finsupp.mem_support_iff.mp hs) t
    obtain ⟨a, b, c1, ha, hb, hc1_in, hc1_sm, hc1_bd⟩ := p1a_homotopy_to_arc hsm hs1
    obtain ⟨m, c2, hc2_in, hc2_sm, hc2_bd⟩ :=
      p1a_arc_homologous_loop (hs1 (_root_.stdSimplex.vertex 0))
        (hs1 (_root_.stdSimplex.vertex 1)) ha hb
    refine ⟨m, c2 - c1, cs_chainIn_sub hc2_in hc1_in, isSmoothChain_sub hc2_sm hc1_sm, ?_⟩
    rw [map_sub, hc1_bd, hc2_bd, p1a_argArc_boundary_single]
    abel
  have hs_all : ∀ s : Simplex 1 ℂ,
      ∃ (m : ℤ) (b : Chain 2 ℂ),
        s ∈ z.support →
          ChainIn {w : ℂ | ‖w‖ = 1} b ∧ IsSmoothChain b ∧
          boundary 1 b =
            Finsupp.single s 1 + p1a_constEdge (boundary 0 (Finsupp.single s 1)) -
              (p1a_argArc (boundary 0 (Finsupp.single s 1)) +
                (m : ℚ) • Finsupp.single p1_loop 1) := by
    intro s
    by_cases hs : s ∈ z.support
    · obtain ⟨m, b, hb1, hb2, hb3⟩ := hs_step s hs
      exact ⟨m, b, fun _ => ⟨hb1, hb2, hb3⟩⟩
    · exact ⟨0, 0, fun h => (hs h).elim⟩
  choose ms bs hbs using hs_all
  let q : ℚ := ∑ s ∈ z.support, z s * (ms s : ℚ)
  let a : Chain 2 ℂ := ∑ s ∈ z.support, z s • bs s
  refine ⟨q, a, ?_, ?_, ?_⟩
  · refine p1a_chainIn_sum_finset z.support _ fun s hs => ?_
    exact p1a_chainIn_smul (z s) (hbs s hs).1
  · refine p1a_isSmoothChain_sum_finset z.support _ fun s hs => ?_
    exact isSmoothChain_smul (z s) (hbs s hs).2.1
  · have hz_sum : z = ∑ s ∈ z.support, z s • Finsupp.single s (1 : ℚ) := by
      conv_lhs => rw [← Finsupp.sum_single z, Finsupp.sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    have hconst : (∑ s ∈ z.support, z s • p1a_constEdge (boundary 0 (Finsupp.single s (1 : ℚ)))) = 0 := by
      simp_rw [← map_smul, ← map_sum, ← hz_sum, hzC, map_zero]
    have harg : (∑ s ∈ z.support, z s • p1a_argArc (boundary 0 (Finsupp.single s (1 : ℚ)))) = 0 := by
      simp_rw [← map_smul, ← map_sum, ← hz_sum, hzC, map_zero]
    dsimp only [a, q]
    rw [map_sum]
    calc
      ∑ s ∈ z.support, boundary 1 (z s • bs s)
          = ∑ s ∈ z.support, z s • (Finsupp.single s 1 + p1a_constEdge (boundary 0 (Finsupp.single s 1)) -
              (p1a_argArc (boundary 0 (Finsupp.single s 1)) + (ms s : ℚ) • Finsupp.single p1_loop 1)) := by
            refine Finset.sum_congr rfl fun s hs => ?_
            rw [map_smul, (hbs s hs).2.2]
      _ = (∑ s ∈ z.support, z s • Finsupp.single s (1 : ℚ)) +
            (∑ s ∈ z.support, z s • p1a_constEdge (boundary 0 (Finsupp.single s (1 : ℚ)))) -
            ((∑ s ∈ z.support, z s • p1a_argArc (boundary 0 (Finsupp.single s (1 : ℚ)))) +
              (∑ s ∈ z.support, (z s * (ms s : ℚ)) • Finsupp.single p1_loop (1 : ℚ))) := by
            simp only [smul_sub, smul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, smul_smul]
      _ = z - (∑ s ∈ z.support, z s * (ms s : ℚ)) • Finsupp.single p1_loop (1 : ℚ) := by
            rw [← hz_sum, hconst, harg, add_zero, zero_add, Finset.sum_smul]

/-! ### 5. Main Theorem: S1 Winding Homology in C* -/

theorem p1_cstar_cycle1_homologous_loop {z : Chain 1 ℂ}
    (hzX : ChainIn {w : ℂ | w ≠ 0} z) (hzS : IsSmoothChain z) (hzC : boundary 0 z = 0) :
    ∃ (q : ℚ) (a : Chain 2 ℂ),
      ChainIn {w : ℂ | w ≠ 0} a ∧ IsSmoothChain a ∧
      boundary 1 a = z - q • Finsupp.single p1_loop (1 : ℚ) := by
  obtain ⟨zS, a_rad, hzS_in, hzS_sm, hzS_cyc, ha_rad_in, ha_rad_sm, ha_rad_bd⟩ :=
    p1a_radial_retraction hzX hzS hzC
  obtain ⟨q, a_ang, ha_ang_in, ha_ang_sm, ha_ang_bd⟩ :=
    p1a_unitCircle_cycle1_homologous_loop hzS_in hzS_sm hzS_cyc
  have ha_ang_nz : ChainIn {w : ℂ | w ≠ 0} a_ang := fun s hs t => by
    have hnorm : ‖s t‖ = 1 := ha_ang_in s hs t
    intro h0
    rw [h0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  refine ⟨q, a_ang - a_rad, cs_chainIn_sub ha_ang_nz ha_rad_in,
    isSmoothChain_sub ha_ang_sm ha_rad_sm, ?_⟩
  rw [map_sub, ha_ang_bd, ha_rad_bd]
  abel

end P1S1Winding


/-! ## CP1 Charts, Contractibility, Fundamental Cycle and Fubini-Study Nonzero Period -/

section P1ChartsFS

/-! ### Part 1: CP1, Open Cover, Charts and SmoothProj 1 1 CP1 -/

/-- Complex projective line `CP^1` inside `HSpace 1`. -/
def CP1 : Set (HSpace 1) :=
  {P | ∃ z : Fin 2 → ℂ, z ≠ 0 ∧ projPt z = P}

/-- Standard affine open chart `U_0 = {P ∈ CP^1 | P_{00} ≠ 0}`. -/
def p1_U0 : Set (HSpace 1) :=
  {P ∈ CP1 | P (0, 0) ≠ 0}

/-- Standard affine open chart `U_1 = {P ∈ CP^1 | P_{11} ≠ 0}`. -/
def p1_U1 : Set (HSpace 1) :=
  {P ∈ CP1 | P (1, 1) ≠ 0}

lemma p1b_normSum_fin2 (z : Fin 2 → ℂ) :
    (∑ j : Fin 2, z j * star (z j)) =
      ((Complex.normSq (z 0) + Complex.normSq (z 1) : ℝ) : ℂ) := by
  rw [Fin.sum_univ_two]
  simp only [Complex.star_def, Complex.mul_conj, Complex.ofReal_add]

lemma p1b_normSum_fin2_pos {z : Fin 2 → ℂ} (hz : z ≠ 0) :
    0 < Complex.normSq (z 0) + Complex.normSq (z 1) := by
  by_cases h0 : z 0 = 0
  · have h1 : z 1 ≠ 0 := by
      intro h1
      apply hz
      funext i
      fin_cases i <;> assumption
    have hp := Complex.normSq_pos.mpr h1
    linarith [Complex.normSq_nonneg (z 0)]
  · have hp := Complex.normSq_pos.mpr h0
    linarith [Complex.normSq_nonneg (z 1)]

lemma p1b_projPt_smul {c : ℂ} (hc : c ≠ 0) (z : Fin 2 → ℂ) :
    projPt (c • z) = projPt z := by
  funext ⟨i, j⟩
  simp only [projPt, Pi.smul_apply, smul_eq_mul, star_mul']
  have hden : c * star c ≠ 0 := mul_ne_zero hc (star_ne_zero.mpr hc)
  have hnum : c * z i * (star c * star (z j)) = (c * star c) * (z i * star (z j)) := by ring
  have hsum : (∑ l : Fin 2, c * z l * (star c * star (z l))) =
      (c * star c) * ∑ l : Fin 2, z l * star (z l) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [hnum, hsum, mul_div_mul_left _ _ hden]

lemma p1_diag_sum_one :
    ∀ P ∈ CP1, (P (0, 0)).re + (P (1, 1)).re = 1 ∧
      0 ≤ (P (0, 0)).re ∧ 0 ≤ (P (1, 1)).re ∧
      (P (0, 0)).im = 0 ∧ (P (1, 1)).im = 0 := by
  rintro P ⟨z, hz, rfl⟩
  let D : ℝ := Complex.normSq (z 0) + Complex.normSq (z 1)
  have hD_pos : 0 < D := p1b_normSum_fin2_pos hz
  have h00 : projPt z (0, 0) = ((Complex.normSq (z 0) / D : ℝ) : ℂ) := by
    simp only [projPt]
    rw [p1b_normSum_fin2]
    simp only [Complex.star_def, Complex.mul_conj, Complex.ofReal_div]
    rfl
  have h11 : projPt z (1, 1) = ((Complex.normSq (z 1) / D : ℝ) : ℂ) := by
    simp only [projPt]
    rw [p1b_normSum_fin2]
    simp only [Complex.star_def, Complex.mul_conj, Complex.ofReal_div]
    rfl
  rw [h00, h11]
  refine ⟨?_, ?_, ?_, Complex.ofReal_im _, Complex.ofReal_im _⟩
  · simp only [Complex.ofReal_re]
    rw [← add_div, div_self hD_pos.ne']
  · simp only [Complex.ofReal_re]
    exact div_nonneg (Complex.normSq_nonneg _) hD_pos.le
  · simp only [Complex.ofReal_re]
    exact div_nonneg (Complex.normSq_nonneg _) hD_pos.le

lemma p1b_normSum_phi0 (w : ℂ) :
    (∑ j : Fin 2, (![1, w] j) * star (![1, w] j)) = ((1 + Complex.normSq w : ℝ) : ℂ) := by
  rw [p1b_normSum_fin2]
  simp

lemma p1b_normSum_phi1 (z : ℂ) :
    (∑ j : Fin 2, (![z, 1] j) * star (![z, 1] j)) = ((Complex.normSq z + 1 : ℝ) : ℂ) := by
  rw [p1b_normSum_fin2]
  simp

lemma p1b_contDiff_one_add_normSq (r : ℕ) :
    ContDiff ℝ r (fun w : ℂ => ((1 + Complex.normSq w : ℝ) : ℂ)) := by
  have hfun : (fun w : ℂ => ((1 + Complex.normSq w : ℝ) : ℂ)) =
      fun w => (1 : ℂ) + w * Complex.conjCLE w := by
    funext w
    simp [Complex.mul_conj]
  rw [hfun]
  exact contDiff_const.add (contDiff_id.mul Complex.conjCLE.contDiff)

lemma p1b_one_add_normSq_ne_zero (w : ℂ) :
    ((1 + Complex.normSq w : ℝ) : ℂ) ≠ 0 := by
  have hpos : (0 : ℝ) < 1 + Complex.normSq w := by
    linarith [Complex.normSq_nonneg w]
  exact Complex.ofReal_ne_zero.mpr hpos.ne'

lemma p1b_contDiff_phi0_fun :
    ∀ r : ℕ, ContDiff ℝ r (fun w : ℂ => projPt ![1, w]) := by
  intro r
  rw [contDiff_pi]
  intro ⟨i, j⟩
  have hden : ContDiff ℝ r (fun w : ℂ => ((1 + Complex.normSq w : ℝ) : ℂ)) :=
    p1b_contDiff_one_add_normSq r
  have hne : ∀ w : ℂ, ((1 + Complex.normSq w : ℝ) : ℂ) ≠ 0 := p1b_one_add_normSq_ne_zero
  have hcoord : ∀ k : Fin 2, ContDiff ℝ r (fun w : ℂ => ![1, w] k) := by
    intro k
    fin_cases k
    · exact contDiff_const
    · exact contDiff_id
  have hnum : ContDiff ℝ r (fun w : ℂ => ![1, w] i * star (![1, w] j)) :=
    (hcoord i).mul (Complex.conjCLE.contDiff.comp (hcoord j))
  have heq : (fun w : ℂ => projPt ![1, w] (i, j)) =
      fun w => (![1, w] i * star (![1, w] j)) * (((1 + Complex.normSq w : ℝ) : ℂ))⁻¹ := by
    funext w
    simp only [projPt, div_eq_mul_inv]
    rw [p1b_normSum_phi0]
  rw [heq]
  exact hnum.mul (ContDiff.inv hden hne)

/-- Standard affine chart `φ_0 : ℂ → CP^1`, `w ↦ [1 : w]`. -/
noncomputable def p1_phi0 : C(ℂ, HSpace 1) :=
  ⟨fun w => projPt ![1, w], (p1b_contDiff_phi0_fun 0).continuous⟩

lemma p1_contDiff_phi0 : ∀ r : ℕ, ContDiff ℝ r p1_phi0 :=
  p1b_contDiff_phi0_fun

lemma p1b_contDiff_phi1_fun :
    ∀ r : ℕ, ContDiff ℝ r (fun z : ℂ => projPt ![z, 1]) := by
  intro r
  rw [contDiff_pi]
  intro ⟨i, j⟩
  have hden : ContDiff ℝ r (fun z : ℂ => ((Complex.normSq z + 1 : ℝ) : ℂ)) := by
    have heq : (fun z : ℂ => ((Complex.normSq z + 1 : ℝ) : ℂ)) =
        fun z => ((1 + Complex.normSq z : ℝ) : ℂ) := by
      funext z; ring_nf
    rw [heq]
    exact p1b_contDiff_one_add_normSq r
  have hne : ∀ z : ℂ, ((Complex.normSq z + 1 : ℝ) : ℂ) ≠ 0 := by
    intro z
    have hpos : (0 : ℝ) < Complex.normSq z + 1 := by linarith [Complex.normSq_nonneg z]
    exact Complex.ofReal_ne_zero.mpr hpos.ne'
  have hcoord : ∀ k : Fin 2, ContDiff ℝ r (fun z : ℂ => ![z, 1] k) := by
    intro k
    fin_cases k
    · exact contDiff_id
    · exact contDiff_const
  have hnum : ContDiff ℝ r (fun z : ℂ => ![z, 1] i * star (![z, 1] j)) :=
    (hcoord i).mul (Complex.conjCLE.contDiff.comp (hcoord j))
  have heq : (fun z : ℂ => projPt ![z, 1] (i, j)) =
      fun z => (![z, 1] i * star (![z, 1] j)) * (((Complex.normSq z + 1 : ℝ) : ℂ))⁻¹ := by
    funext z
    simp only [projPt, div_eq_mul_inv]
    rw [p1b_normSum_phi1]
  rw [heq]
  exact hnum.mul (ContDiff.inv hden hne)

/-- Standard affine chart `φ_1 : ℂ → CP^1`, `z ↦ [z : 1]`. -/
noncomputable def p1_phi1 : C(ℂ, HSpace 1) :=
  ⟨fun z => projPt ![z, 1], (p1b_contDiff_phi1_fun 0).continuous⟩

lemma p1_contDiff_phi1 : ∀ r : ℕ, ContDiff ℝ r p1_phi1 :=
  p1b_contDiff_phi1_fun

lemma p1_phi0_mem_U0 : ∀ w : ℂ, p1_phi0 w ∈ p1_U0 := by
  intro w
  refine ⟨⟨![1, w], ?_, rfl⟩, ?_⟩
  · intro h0
    have h1 := congrFun h0 0
    simp at h1
  · change projPt ![1, w] (0, 0) ≠ 0
    simp only [projPt]
    rw [p1b_normSum_phi0]
    simp only [Matrix.cons_val_zero, star_one, mul_one, one_div, ne_eq, inv_eq_zero]
    exact p1b_one_add_normSq_ne_zero w

lemma p1_phi1_mem_U1 : ∀ z : ℂ, p1_phi1 z ∈ p1_U1 := by
  intro z
  refine ⟨⟨![z, 1], ?_, rfl⟩, ?_⟩
  · intro h0
    have h1 := congrFun h0 1
    simp at h1
  · change projPt ![z, 1] (1, 1) ≠ 0
    simp only [projPt]
    rw [p1b_normSum_phi1]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, star_one, mul_one, one_div, ne_eq,
      inv_eq_zero]
    have hpos : (0 : ℝ) < Complex.normSq z + 1 := by linarith [Complex.normSq_nonneg z]
    exact Complex.ofReal_ne_zero.mpr hpos.ne'

lemma p1_phi1_inv_eq_phi0 : ∀ w : ℂ, w ≠ 0 → p1_phi1 w⁻¹ = p1_phi0 w := by
  intro w hw
  have hvec : (![w⁻¹, 1] : Fin 2 → ℂ) = w⁻¹ • ![1, w] := by
    funext i
    fin_cases i <;> simp [hw]
  change projPt ![w⁻¹, 1] = projPt ![1, w]
  rw [hvec, p1b_projPt_smul (inv_ne_zero hw)]

lemma p1b_phi0_left_inv (w : ℂ) :
    p1_phi0 w (1, 0) / p1_phi0 w (0, 0) = w := by
  change (projPt ![1, w] (1, 0)) / (projPt ![1, w] (0, 0)) = w
  simp only [projPt]
  rw [p1b_normSum_phi0]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, star_one, mul_one, one_div]
  rw [div_inv_eq_mul, div_mul_cancel₀ _ (p1b_one_add_normSq_ne_zero w)]

lemma p1b_phi1_left_inv (z : ℂ) :
    p1_phi1 z (0, 1) / p1_phi1 z (1, 1) = z := by
  change (projPt ![z, 1] (0, 1)) / (projPt ![z, 1] (1, 1)) = z
  have hne : ((Complex.normSq z + 1 : ℝ) : ℂ) ≠ 0 := by
    have hpos : (0 : ℝ) < Complex.normSq z + 1 := by linarith [Complex.normSq_nonneg z]
    exact Complex.ofReal_ne_zero.mpr hpos.ne'
  simp only [projPt]
  rw [p1b_normSum_phi1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, star_one, mul_one, one_div]
  rw [div_inv_eq_mul, div_mul_cancel₀ _ hne]

lemma p1b_phi0_injective : Function.Injective p1_phi0 := by
  intro w₁ w₂ h
  have h' := congrArg (fun P : HSpace 1 => P (1, 0) / P (0, 0)) h
  simpa only [p1b_phi0_left_inv] using h'

lemma p1b_phi1_injective : Function.Injective p1_phi1 := by
  intro z₁ z₂ h
  have h' := congrArg (fun P : HSpace 1 => P (0, 1) / P (1, 1)) h
  simpa only [p1b_phi1_left_inv] using h'

lemma p1b_projAlg_CP1 : ProjAlg 1 CP1 := by
  refine ⟨{(0 : MvPolynomial (Fin 2) ℂ)}, ?_, ?_⟩
  · intro f hf
    rw [Set.mem_singleton_iff.mp hf]
    exact ⟨0, MvPolynomial.isHomogeneous_zero _ _ 0⟩
  · intro x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, rfl, fun f hf => by rw [Set.mem_singleton_iff.mp hf, map_zero]⟩
    · rintro ⟨z, hz, rfl, _⟩
      exact ⟨z, hz, rfl⟩

lemma p1b_isConnected_CP1 : IsConnected CP1 := by
  have h0_mem : p1_phi0 0 ∈ CP1 := (p1_phi0_mem_U0 0).1
  refine IsPathConnected.isConnected ⟨p1_phi0 0, h0_mem, ?_⟩
  intro P hP
  rcases hP with ⟨z, hz, rfl⟩
  have hne : z 0 ≠ 0 ∨ z 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hz
    funext i
    fin_cases i <;> [exact h.1; exact h.2]
  rcases hne with hz0 | hz1
  · let w : ℂ := z 1 / z 0
    have hP_eq : projPt z = p1_phi0 w := by
      change projPt z = projPt ![1, z 1 / z 0]
      have hvec : (![1, z 1 / z 0] : Fin 2 → ℂ) = (z 0)⁻¹ • z := by
        funext i
        fin_cases i
        · simp [hz0]
        · simp [div_eq_mul_inv, mul_comm]
      rw [hvec, p1b_projPt_smul (inv_ne_zero hz0)]
    rw [hP_eq]
    refine ⟨⟨⟨fun t => p1_phi0 ((t : ℝ) • w),
        p1_phi0.continuous.comp (continuous_subtype_val.smul continuous_const)⟩,
        by simp, by simp⟩, fun t => (p1_phi0_mem_U0 _).1⟩
  · let u : ℂ := z 0 / z 1
    have hP_eq : projPt z = p1_phi1 u := by
      change projPt z = projPt ![z 0 / z 1, 1]
      have hvec : (![z 0 / z 1, 1] : Fin 2 → ℂ) = (z 1)⁻¹ • z := by
        funext i
        fin_cases i
        · simp [div_eq_mul_inv, mul_comm]
        · simp [hz1]
      rw [hvec, p1b_projPt_smul (inv_ne_zero hz1)]
    rw [hP_eq]
    have hj1 : JoinedIn CP1 (p1_phi0 0) (p1_phi0 1) :=
      ⟨⟨⟨fun t => p1_phi0 ((t : ℝ) • (1 : ℂ)),
         p1_phi0.continuous.comp (continuous_subtype_val.smul continuous_const)⟩,
         by simp, by simp⟩, fun t => (p1_phi0_mem_U0 _).1⟩
    have hj2 : JoinedIn CP1 (p1_phi1 1) (p1_phi1 u) :=
      ⟨⟨⟨fun t => p1_phi1 ((1 - (t : ℝ)) • (1 : ℂ) + (t : ℝ) • u),
         p1_phi1.continuous.comp
           (((continuous_const.sub continuous_subtype_val).smul continuous_const).add
             (continuous_subtype_val.smul continuous_const))⟩,
         by simp, by simp⟩, fun t => (p1_phi1_mem_U1 _).1⟩
    have h1eq : p1_phi0 1 = p1_phi1 1 := by
      simpa using (p1_phi1_inv_eq_phi0 1 one_ne_zero).symm
    rw [h1eq] at hj1
    exact hj1.trans hj2

/-- `CP^1` satisfies `SmoothProj 1 1 CP1`. -/
theorem p1_smoothProj_CP1 : SmoothProj 1 1 CP1 := by
  refine ⟨p1b_projAlg_CP1, p1b_isConnected_CP1, ?_⟩
  intro x hx
  rcases hx with ⟨z, hz, rfl⟩
  have hne : z 0 ≠ 0 ∨ z 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hz
    funext i
    fin_cases i <;> [exact h.1; exact h.2]
  rcases hne with hz0 | hz1
  · let U : Set (HChartSpace 1) := Set.univ
    let V : Set (HSpace 1) := {P | P (0, 0) ≠ 0}
    let g : HChartSpace 1 → (Fin 2 → ℂ) := fun u => ![1, u 0]
    let h : HSpace 1 → HChartSpace 1 := fun P _ => P (1, 0) / P (0, 0)
    refine ⟨U, V, g, h, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨isOpen_univ, ?_, fun u _ => ⟨?_, ?_⟩⟩
      · refine (differentiable_pi.mpr fun i => ?_).differentiableOn
        fin_cases i
        · exact differentiable_const (1 : ℂ)
        · exact differentiable_apply (0 : Fin 1)
      · intro h0
        have h1 := congrFun h0 0
        simp [g] at h1
      · exact ⟨g u, fun h0 => by have h1 := congrFun h0 0; simp [g] at h1, rfl⟩
    · exact isOpen_ne.preimage (continuous_apply (0, 0))
    · change projPt z (0, 0) ≠ 0
      simp only [projPt]
      rw [p1b_normSum_fin2]
      refine div_ne_zero ?_ (Complex.ofReal_ne_zero.mpr (p1b_normSum_fin2_pos hz).ne')
      exact mul_ne_zero hz0 (star_ne_zero.mpr hz0)
    · ext P
      simp only [Set.mem_image, U, Set.mem_univ, true_and, Set.mem_inter_iff, V,
        Set.mem_ofPred_eq]
      constructor
      · rintro ⟨u, rfl⟩
        exact p1_phi0_mem_U0 (u 0)
      · rintro ⟨⟨w, hw, rfl⟩, hP0⟩
        have hw0 : w 0 ≠ 0 := by
          intro h0
          apply hP0
          simp [projPt, h0]
        refine ⟨fun _ => w 1 / w 0, ?_⟩
        have hvec : g (fun _ => w 1 / w 0) = (w 0)⁻¹ • w := by
          funext i
          fin_cases i
          · simp [g, hw0]
          · simp [g, div_eq_mul_inv, mul_comm]
        rw [hvec, p1b_projPt_smul (inv_ne_zero hw0)]
    · refine continuousOn_pi.mpr fun _ => ?_
      exact (continuous_apply (1, 0)).continuousOn.div (continuous_apply (0, 0)).continuousOn
        fun P hP => hP.2
    · intro u _
      funext i
      fin_cases i
      exact p1b_phi0_left_inv (u 0)
    · intro u _
      have hf_diff : DifferentiableAt ℝ (fun t : HChartSpace 1 => projPt (g t)) u := by
        have hfun : (fun t : HChartSpace 1 => projPt (g t)) = fun t => p1_phi0 (t 0) := rfl
        rw [hfun]
        exact ((p1_contDiff_phi0 1).differentiable one_ne_zero (u 0)).comp u
          (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1) : HChartSpace 1 →L[ℝ] ℂ).differentiableAt
      have hh_diff : DifferentiableAt ℝ h (projPt (g u)) := by
        refine differentiableAt_pi.mpr fun _ => ?_
        have hP0 : projPt (g u) (0, 0) ≠ 0 := (p1_phi0_mem_U0 (u 0)).2
        have hd1 : DifferentiableAt ℝ (fun P : HSpace 1 => P (1, 0)) (projPt (g u)) :=
          (ContinuousLinearMap.proj (R := ℝ) (1, 0) : HSpace 1 →L[ℝ] ℂ).differentiableAt
        have hd2 : DifferentiableAt ℝ (fun P : HSpace 1 => P (0, 0)) (projPt (g u)) :=
          (ContinuousLinearMap.proj (R := ℝ) (0, 0) : HSpace 1 →L[ℝ] ℂ).differentiableAt
        have hdinv : DifferentiableAt ℝ (fun P : HSpace 1 => (P (0, 0))⁻¹) (projPt (g u)) :=
          ((differentiableAt_inv (𝕜 := ℂ) hP0).restrictScalars ℝ).comp (projPt (g u)) hd2
        simpa only [h, div_eq_mul_inv] using DifferentiableAt.fun_mul hd1 hdinv
      have hcomp : h ∘ (fun t : HChartSpace 1 => projPt (g t)) = id := by
        funext t i
        fin_cases i
        exact p1b_phi0_left_inv (t 0)
      have hder := (hh_diff.hasFDerivAt.comp u hf_diff.hasFDerivAt)
      rw [hcomp] at hder
      have hid := hder.unique (hasFDerivAt_id u)
      intro v₁ v₂ hv
      have h1 := congrArg (fun f : HChartSpace 1 →L[ℝ] HChartSpace 1 => f v₁) hid
      have h2 := congrArg (fun f : HChartSpace 1 →L[ℝ] HChartSpace 1 => f v₂) hid
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
      rw [← h1, ← h2, hv]
  · let U : Set (HChartSpace 1) := Set.univ
    let V : Set (HSpace 1) := {P | P (1, 1) ≠ 0}
    let g : HChartSpace 1 → (Fin 2 → ℂ) := fun u => ![u 0, 1]
    let h : HSpace 1 → HChartSpace 1 := fun P _ => P (0, 1) / P (1, 1)
    refine ⟨U, V, g, h, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨isOpen_univ, ?_, fun u _ => ⟨?_, ?_⟩⟩
      · refine (differentiable_pi.mpr fun i => ?_).differentiableOn
        fin_cases i
        · exact differentiable_apply (0 : Fin 1)
        · exact differentiable_const (1 : ℂ)
      · intro h0
        have h1 := congrFun h0 1
        simp [g] at h1
      · exact ⟨g u, fun h0 => by have h1 := congrFun h0 1; simp [g] at h1, rfl⟩
    · exact isOpen_ne.preimage (continuous_apply (1, 1))
    · change projPt z (1, 1) ≠ 0
      simp only [projPt]
      rw [p1b_normSum_fin2]
      refine div_ne_zero ?_ (Complex.ofReal_ne_zero.mpr (p1b_normSum_fin2_pos hz).ne')
      exact mul_ne_zero hz1 (star_ne_zero.mpr hz1)
    · ext P
      simp only [Set.mem_image, U, Set.mem_univ, true_and, Set.mem_inter_iff, V,
        Set.mem_ofPred_eq]
      constructor
      · rintro ⟨u, rfl⟩
        exact p1_phi1_mem_U1 (u 0)
      · rintro ⟨⟨w, hw, rfl⟩, hP1⟩
        have hw1 : w 1 ≠ 0 := by
          intro h1
          apply hP1
          simp [projPt, h1]
        refine ⟨fun _ => w 0 / w 1, ?_⟩
        have hvec : g (fun _ => w 0 / w 1) = (w 1)⁻¹ • w := by
          funext i
          fin_cases i
          · simp [g, div_eq_mul_inv, mul_comm]
          · simp [g, hw1]
        rw [hvec, p1b_projPt_smul (inv_ne_zero hw1)]
    · refine continuousOn_pi.mpr fun _ => ?_
      exact (continuous_apply (0, 1)).continuousOn.div (continuous_apply (1, 1)).continuousOn
        fun P hP => hP.2
    · intro u _
      funext i
      fin_cases i
      exact p1b_phi1_left_inv (u 0)
    · intro u _
      have hf_diff : DifferentiableAt ℝ (fun t : HChartSpace 1 => projPt (g t)) u := by
        have hfun : (fun t : HChartSpace 1 => projPt (g t)) = fun t => p1_phi1 (t 0) := rfl
        rw [hfun]
        exact ((p1_contDiff_phi1 1).differentiable one_ne_zero (u 0)).comp u
          (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1) : HChartSpace 1 →L[ℝ] ℂ).differentiableAt
      have hh_diff : DifferentiableAt ℝ h (projPt (g u)) := by
        refine differentiableAt_pi.mpr fun _ => ?_
        have hP1 : projPt (g u) (1, 1) ≠ 0 := (p1_phi1_mem_U1 (u 0)).2
        have hd1 : DifferentiableAt ℝ (fun P : HSpace 1 => P (0, 1)) (projPt (g u)) :=
          (ContinuousLinearMap.proj (R := ℝ) (0, 1) : HSpace 1 →L[ℝ] ℂ).differentiableAt
        have hd2 : DifferentiableAt ℝ (fun P : HSpace 1 => P (1, 1)) (projPt (g u)) :=
          (ContinuousLinearMap.proj (R := ℝ) (1, 1) : HSpace 1 →L[ℝ] ℂ).differentiableAt
        have hdinv : DifferentiableAt ℝ (fun P : HSpace 1 => (P (1, 1))⁻¹) (projPt (g u)) :=
          ((differentiableAt_inv (𝕜 := ℂ) hP1).restrictScalars ℝ).comp (projPt (g u)) hd2
        simpa only [h, div_eq_mul_inv] using DifferentiableAt.fun_mul hd1 hdinv
      have hcomp : h ∘ (fun t : HChartSpace 1 => projPt (g t)) = id := by
        funext t i
        fin_cases i
        exact p1b_phi1_left_inv (t 0)
      have hder := (hh_diff.hasFDerivAt.comp u hf_diff.hasFDerivAt)
      rw [hcomp] at hder
      have hid := hder.unique (hasFDerivAt_id u)
      intro v₁ v₂ hv
      have h1 := congrArg (fun f : HChartSpace 1 →L[ℝ] HChartSpace 1 => f v₁) hid
      have h2 := congrArg (fun f : HChartSpace 1 →L[ℝ] HChartSpace 1 => f v₂) hid
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
      rw [← h1, ← h2, hv]

/-! ### Part 2: Smooth Pullback and Degree-2 Contractibility of `p1_U0` and `p1_U1` -/

/-- Smooth positive clamping function equal to `x` on `[δ, ∞)` and bounded below by `δ / 2`. -/
noncomputable def p1b_posClamp (δ x : ℝ) : ℝ :=
  (1 - Real.smoothTransition ((x - δ / 2) / (δ / 2))) * (δ / 2) +
    Real.smoothTransition ((x - δ / 2) / (δ / 2)) * x

lemma p1b_contDiff_posClamp (δ : ℝ) (r : ℕ) : ContDiff ℝ r (p1b_posClamp δ) := by
  unfold p1b_posClamp
  have harg : ContDiff ℝ r (fun x : ℝ => (x - δ / 2) / (δ / 2)) :=
    (contDiff_id.sub contDiff_const).div_const (δ / 2)
  have hst : ContDiff ℝ r (fun x : ℝ => Real.smoothTransition ((x - δ / 2) / (δ / 2))) :=
    (Real.smoothTransition.contDiff (n := (r : ℕ∞))).comp harg
  exact ((contDiff_const.sub hst).mul contDiff_const).add (hst.mul contDiff_id)

lemma p1b_posClamp_eq_self {δ x : ℝ} (hδ : 0 < δ) (hx : δ ≤ x) :
    p1b_posClamp δ x = x := by
  have h1 : 1 ≤ (x - δ / 2) / (δ / 2) := by
    rw [le_div_iff₀ (half_pos hδ)]
    linarith
  simp [p1b_posClamp, Real.smoothTransition.one_of_one_le h1]

lemma p1b_half_le_posClamp {δ x : ℝ} (hδ : 0 < δ) :
    δ / 2 ≤ p1b_posClamp δ x := by
  unfold p1b_posClamp
  set t : ℝ := Real.smoothTransition ((x - δ / 2) / (δ / 2))
  by_cases hx : x ≤ δ / 2
  · have hle : (x - δ / 2) / (δ / 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (half_pos hδ).le
    have ht0 : t = 0 := Real.smoothTransition.zero_of_nonpos hle
    simp [ht0]
  · have hx' : δ / 2 < x := not_le.mp hx
    have ht0 : 0 ≤ t := Real.smoothTransition.nonneg _
    have ht1 : t ≤ 1 := Real.smoothTransition.le_one _
    nlinarith

/-- Globally smooth clamped inverse chart map on `p1_U0`. -/
noncomputable def p1b_psi0 (δ : ℝ) (hδ : 0 < δ) : C(HSpace 1, ℂ) :=
  ⟨fun P => P (1, 0) / Complex.ofReal (p1b_posClamp δ (P (0, 0)).re), by
    refine Continuous.div (continuous_apply (1, 0)) ?_ ?_
    · exact Complex.continuous_ofReal.comp
        ((p1b_contDiff_posClamp δ 0).continuous.comp
          (Complex.continuous_re.comp (continuous_apply (0, 0))))
    · intro P
      exact Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le (half_pos hδ) (p1b_half_le_posClamp hδ)).ne'⟩

lemma p1b_contDiff_psi0 {δ : ℝ} (hδ : 0 < δ) (r : ℕ) : ContDiff ℝ r (p1b_psi0 δ hδ) := by
  change ContDiff ℝ r (fun P : HSpace 1 =>
    P (1, 0) / Complex.ofReal (p1b_posClamp δ (P (0, 0)).re))
  have hnum : ContDiff ℝ r (fun P : HSpace 1 => P (1, 0)) :=
    (ContinuousLinearMap.proj (R := ℝ) (1, 0) : HSpace 1 →L[ℝ] ℂ).contDiff
  have hre : ContDiff ℝ r (fun P : HSpace 1 => (P (0, 0)).re) :=
    Complex.reCLM.contDiff.comp
      (ContinuousLinearMap.proj (R := ℝ) (0, 0) : HSpace 1 →L[ℝ] ℂ).contDiff
  have hden : ContDiff ℝ r (fun P : HSpace 1 => Complex.ofReal (p1b_posClamp δ (P (0, 0)).re)) :=
    Complex.ofRealCLM.contDiff.comp ((p1b_contDiff_posClamp δ r).comp hre)
  exact hnum.mul (ContDiff.inv hden fun P =>
    Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le (half_pos hδ) (p1b_half_le_posClamp hδ)).ne')

/-- Globally smooth clamped inverse chart map on `p1_U1`. -/
noncomputable def p1b_psi1 (δ : ℝ) (hδ : 0 < δ) : C(HSpace 1, ℂ) :=
  ⟨fun P => P (0, 1) / Complex.ofReal (p1b_posClamp δ (P (1, 1)).re), by
    refine Continuous.div (continuous_apply (0, 1)) ?_ ?_
    · exact Complex.continuous_ofReal.comp
        ((p1b_contDiff_posClamp δ 0).continuous.comp
          (Complex.continuous_re.comp (continuous_apply (1, 1))))
    · intro P
      exact Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le (half_pos hδ) (p1b_half_le_posClamp hδ)).ne'⟩

lemma p1b_contDiff_psi1 {δ : ℝ} (hδ : 0 < δ) (r : ℕ) : ContDiff ℝ r (p1b_psi1 δ hδ) := by
  change ContDiff ℝ r (fun P : HSpace 1 =>
    P (0, 1) / Complex.ofReal (p1b_posClamp δ (P (1, 1)).re))
  have hnum : ContDiff ℝ r (fun P : HSpace 1 => P (0, 1)) :=
    (ContinuousLinearMap.proj (R := ℝ) (0, 1) : HSpace 1 →L[ℝ] ℂ).contDiff
  have hre : ContDiff ℝ r (fun P : HSpace 1 => (P (1, 1)).re) :=
    Complex.reCLM.contDiff.comp
      (ContinuousLinearMap.proj (R := ℝ) (1, 1) : HSpace 1 →L[ℝ] ℂ).contDiff
  have hden : ContDiff ℝ r (fun P : HSpace 1 => Complex.ofReal (p1b_posClamp δ (P (1, 1)).re)) :=
    Complex.ofRealCLM.contDiff.comp ((p1b_contDiff_posClamp δ r).comp hre)
  exact hnum.mul (ContDiff.inv hden fun P =>
    Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le (half_pos hδ) (p1b_half_le_posClamp hδ)).ne')

lemma p1b_psi0_phi0_inv {δ : ℝ} (hδ : 0 < δ) {P : HSpace 1}
    (hP : P ∈ p1_U0) (hre : δ ≤ (P (0, 0)).re) :
    p1_phi0 (p1b_psi0 δ hδ P) = P ∧ (P ∈ p1_U1 → p1b_psi0 δ hδ P ≠ 0) := by
  rcases hP with ⟨⟨z, hz, rfl⟩, hP0⟩
  have hdiag := p1_diag_sum_one (projPt z) ⟨z, hz, rfl⟩
  have him : (projPt z (0, 0)).im = 0 := hdiag.2.2.2.1
  have hclamp : Complex.ofReal (p1b_posClamp δ (projPt z (0, 0)).re) = projPt z (0, 0) := by
    rw [p1b_posClamp_eq_self hδ hre]
    exact Complex.ext rfl (by simp [him])
  have hz0 : z 0 ≠ 0 := by
    intro h0
    apply hP0
    simp [projPt, h0]
  have hpsi : p1b_psi0 δ hδ (projPt z) = z 1 / z 0 := by
    change projPt z (1, 0) / Complex.ofReal (p1b_posClamp δ (projPt z (0, 0)).re) = z 1 / z 0
    rw [hclamp]
    have hden : (∑ j : Fin 2, z j * star (z j)) ≠ 0 := normSum_ne_zero hz
    simp only [projPt]
    rw [div_div_div_cancel_right₀ hden]
    have hs0 : star (z 0) ≠ 0 := star_ne_zero.mpr hz0
    rw [mul_div_mul_right _ _ hs0]
  rw [hpsi]
  refine ⟨?_, ?_⟩
  · change projPt ![1, z 1 / z 0] = projPt z
    have hvec : (![1, z 1 / z 0] : Fin 2 → ℂ) = (z 0)⁻¹ • z := by
      funext i
      fin_cases i
      · simp [hz0]
      · simp [div_eq_mul_inv, mul_comm]
    rw [hvec, p1b_projPt_smul (inv_ne_zero hz0)]
  · intro hU1
    have hP1 : projPt z (1, 1) ≠ 0 := hU1.2
    have hz1 : z 1 ≠ 0 := by
      intro h1
      apply hP1
      simp [projPt, h1]
    exact div_ne_zero hz1 hz0

lemma p1b_psi1_phi1_inv {δ : ℝ} (hδ : 0 < δ) {P : HSpace 1}
    (hP : P ∈ p1_U1) (hre : δ ≤ (P (1, 1)).re) :
    p1_phi1 (p1b_psi1 δ hδ P) = P ∧ (P ∈ p1_U0 → p1b_psi1 δ hδ P ≠ 0) := by
  rcases hP with ⟨⟨z, hz, rfl⟩, hP1⟩
  have hdiag := p1_diag_sum_one (projPt z) ⟨z, hz, rfl⟩
  have him : (projPt z (1, 1)).im = 0 := hdiag.2.2.2.2
  have hclamp : Complex.ofReal (p1b_posClamp δ (projPt z (1, 1)).re) = projPt z (1, 1) := by
    rw [p1b_posClamp_eq_self hδ hre]
    exact Complex.ext rfl (by simp [him])
  have hz1 : z 1 ≠ 0 := by
    intro h1
    apply hP1
    simp [projPt, h1]
  have hpsi : p1b_psi1 δ hδ (projPt z) = z 0 / z 1 := by
    change projPt z (0, 1) / Complex.ofReal (p1b_posClamp δ (projPt z (1, 1)).re) = z 0 / z 1
    rw [hclamp]
    have hden : (∑ j : Fin 2, z j * star (z j)) ≠ 0 := normSum_ne_zero hz
    simp only [projPt]
    rw [div_div_div_cancel_right₀ hden]
    have hs1 : star (z 1) ≠ 0 := star_ne_zero.mpr hz1
    rw [mul_div_mul_right _ _ hs1]
  rw [hpsi]
  refine ⟨?_, ?_⟩
  · change projPt ![z 0 / z 1, 1] = projPt z
    have hvec : (![z 0 / z 1, 1] : Fin 2 → ℂ) = (z 1)⁻¹ • z := by
      funext i
      fin_cases i
      · simp [div_eq_mul_inv, mul_comm]
      · simp [hz1]
    rw [hvec, p1b_projPt_smul (inv_ne_zero hz1)]
  · intro hU0
    have hP0 : projPt z (0, 0) ≠ 0 := hU0.2
    have hz0 : z 0 ≠ 0 := by
      intro h0
      apply hP0
      simp [projPt, h0]
    exact div_ne_zero hz0 hz1

lemma p1b_exists_min_pos_of_chain {k : ℕ} (f : HSpace 1 → ℝ) (hf : Continuous f)
    {c : Chain k (HSpace 1)} (hc : ∀ s, c s ≠ 0 → ∀ t, 0 < f (s t)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s, c s ≠ 0 → ∀ t, δ ≤ f (s t) := by
  by_cases hne : c.support.Nonempty
  · have hcomp : IsCompact (Set.univ : Set (BarySimplex k)) := isCompact_univ
    have huniv : (Set.univ : Set (BarySimplex k)).Nonempty :=
      ⟨_root_.stdSimplex.vertex 0, Set.mem_univ _⟩
    have hex : ∀ s ∈ c.support, ∃ δs : ℝ, 0 < δs ∧ ∀ t : BarySimplex k, δs ≤ f (s t) := by
      intro s hs
      obtain ⟨t₀, _, ht₀⟩ := hcomp.exists_isMinOn huniv (hf.comp s.continuous).continuousOn
      refine ⟨f (s t₀), hc s (Finsupp.mem_support_iff.mp hs) t₀, fun t => ht₀ (Set.mem_univ t)⟩
    choose δs hδs_pos hδs_le using hex
    let F : c.support → ℝ := fun s => δs s.1 s.2
    have hF_ne : (Finset.univ : Finset c.support).Nonempty := by
      obtain ⟨s, hs⟩ := hne
      exact ⟨⟨s, hs⟩, Finset.mem_univ _⟩
    refine ⟨Finset.univ.inf' hF_ne F, ?_, ?_⟩
    · rw [Finset.lt_inf'_iff]
      intro ⟨s, hs⟩ _
      exact hδs_pos s hs
    · intro s hs t
      have hs_mem : s ∈ c.support := Finsupp.mem_support_iff.mpr hs
      exact le_trans (Finset.inf'_le F (Finset.mem_univ ⟨s, hs_mem⟩)) (hδs_le s hs_mem t)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨1, one_pos, fun s hs _ => ?_⟩
    exact absurd (Finsupp.mem_support_iff.mpr hs) (by rw [hne]; exact Finset.notMem_empty s)

/-- Pullback of any smooth chain in `p1_U0` to `ℂ`. -/
theorem p1_pullback_U0 {k : ℕ} {c : Chain k (HSpace 1)}
    (hcX : ChainIn p1_U0 c) (hcS : IsSmoothChain c) :
    ∃ c' : Chain k ℂ, IsSmoothChain c' ∧ pushChain p1_phi0 c' = c ∧
      (ChainIn (p1_U0 ∩ p1_U1) c → ChainIn {w : ℂ | w ≠ 0} c') := by
  have hpos : ∀ s, c s ≠ 0 → ∀ t : BarySimplex k, 0 < (s t (0, 0)).re := by
    intro s hs t
    have hU0 := hcX s hs t
    have hdiag := p1_diag_sum_one (s t) hU0.1
    have hne : (s t (0, 0)).re ≠ 0 := by
      intro h0
      apply hU0.2
      exact Complex.ext h0 hdiag.2.2.2.1
    exact lt_of_le_of_ne hdiag.2.1 hne.symm
  obtain ⟨δ, hδ, hδ_le⟩ := p1b_exists_min_pos_of_chain
    (fun P : HSpace 1 => (P (0, 0)).re) (Complex.continuous_re.comp (continuous_apply (0, 0))) hpos
  let ψ := p1b_psi0 δ hδ
  refine ⟨pushChain ψ c, isSmoothChain_pushChain (p1b_contDiff_psi0 hδ) hcS, ?_, ?_⟩
  · rw [← pushChain_comp]
    have hsum : pushChain (p1_phi0.comp ψ) c =
        Finsupp.sum c fun s q => q • Finsupp.single (pushSimplex (p1_phi0.comp ψ) s) (1 : ℚ) := by
      unfold pushChain
      rw [Finsupp.linearCombination_apply]
    rw [hsum, Finsupp.sum]
    calc
      ∑ s ∈ c.support, c s • Finsupp.single (pushSimplex (p1_phi0.comp ψ) s) (1 : ℚ)
          = ∑ s ∈ c.support, Finsupp.single s (c s) := by
            refine Finset.sum_congr rfl fun s hs => ?_
            have hne := Finsupp.mem_support_iff.mp hs
            have hps : pushSimplex (p1_phi0.comp ψ) s = s :=
              ContinuousMap.ext fun t => (p1b_psi0_phi0_inv hδ (hcX s hne t) (hδ_le s hne t)).1
            rw [hps, Finsupp.smul_single, smul_eq_mul, mul_one]
      _ = c := Finsupp.sum_single c
  · intro h01 u hu t
    have hmem : pushChain ψ c ∈ Finsupp.supported ℚ ℚ {v : Simplex k ℂ | ∀ x, v x ≠ 0} := by
      unfold pushChain
      rw [Finsupp.linearCombination_apply]
      refine Submodule.finsuppSum_mem _ _ _ _ fun s hs => ?_
      refine Submodule.smul_mem _ _ ?_
      refine Finsupp.single_mem_supported ℚ _ fun x => ?_
      exact (p1b_psi0_phi0_inv hδ (h01 s hs x).1 (hδ_le s hs x)).2 (h01 s hs x).2
    rw [Finsupp.mem_supported] at hmem
    exact hmem (Finsupp.mem_support_iff.mpr hu) t

/-- Pullback of any smooth chain in `p1_U1` to `ℂ`. -/
theorem p1_pullback_U1 {k : ℕ} {c : Chain k (HSpace 1)}
    (hcX : ChainIn p1_U1 c) (hcS : IsSmoothChain c) :
    ∃ c' : Chain k ℂ, IsSmoothChain c' ∧ pushChain p1_phi1 c' = c ∧
      (ChainIn (p1_U0 ∩ p1_U1) c → ChainIn {w : ℂ | w ≠ 0} c') := by
  have hpos : ∀ s, c s ≠ 0 → ∀ t : BarySimplex k, 0 < (s t (1, 1)).re := by
    intro s hs t
    have hU1 := hcX s hs t
    have hdiag := p1_diag_sum_one (s t) hU1.1
    have hne : (s t (1, 1)).re ≠ 0 := by
      intro h0
      apply hU1.2
      exact Complex.ext h0 hdiag.2.2.2.2
    exact lt_of_le_of_ne hdiag.2.2.1 hne.symm
  obtain ⟨δ, hδ, hδ_le⟩ := p1b_exists_min_pos_of_chain
    (fun P : HSpace 1 => (P (1, 1)).re) (Complex.continuous_re.comp (continuous_apply (1, 1))) hpos
  let ψ := p1b_psi1 δ hδ
  refine ⟨pushChain ψ c, isSmoothChain_pushChain (p1b_contDiff_psi1 hδ) hcS, ?_, ?_⟩
  · rw [← pushChain_comp]
    have hsum : pushChain (p1_phi1.comp ψ) c =
        Finsupp.sum c fun s q => q • Finsupp.single (pushSimplex (p1_phi1.comp ψ) s) (1 : ℚ) := by
      unfold pushChain
      rw [Finsupp.linearCombination_apply]
    rw [hsum, Finsupp.sum]
    calc
      ∑ s ∈ c.support, c s • Finsupp.single (pushSimplex (p1_phi1.comp ψ) s) (1 : ℚ)
          = ∑ s ∈ c.support, Finsupp.single s (c s) := by
            refine Finset.sum_congr rfl fun s hs => ?_
            have hne := Finsupp.mem_support_iff.mp hs
            have hps : pushSimplex (p1_phi1.comp ψ) s = s :=
              ContinuousMap.ext fun t => (p1b_psi1_phi1_inv hδ (hcX s hne t) (hδ_le s hne t)).1
            rw [hps, Finsupp.smul_single, smul_eq_mul, mul_one]
      _ = c := Finsupp.sum_single c
  · intro h01 u hu t
    have hmem : pushChain ψ c ∈ Finsupp.supported ℚ ℚ {v : Simplex k ℂ | ∀ x, v x ≠ 0} := by
      unfold pushChain
      rw [Finsupp.linearCombination_apply]
      refine Submodule.finsuppSum_mem _ _ _ _ fun s hs => ?_
      refine Submodule.smul_mem _ _ ?_
      refine Finsupp.single_mem_supported ℚ _ fun x => ?_
      exact (p1b_psi1_phi1_inv hδ (h01 s hs x).2 (hδ_le s hs x)).2 (h01 s hs x).1
    rw [Finsupp.mem_supported] at hmem
    exact hmem (Finsupp.mem_support_iff.mpr hu) t

lemma p1b_pushChain_injective {k : ℕ} {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {f : C(E, F)} (hf : Function.Injective f) : Function.Injective (pushChain (k := k) f) := by
  have hps : Function.Injective (pushSimplex (k := k) f) := by
    intro s₁ s₂ h
    ext t
    exact hf (ContinuousMap.congr_fun h t)
  intro c₁ c₂ h
  ext s
  have hval : ∀ c : Chain k E, pushChain f c (pushSimplex f s) = c s := by
    intro c
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, Finsupp.add_apply, ha, hb]
    | single u q =>
      rw [pushChain_single]
      by_cases hus : u = s
      · subst hus; simp
      · have hne : pushSimplex f u ≠ pushSimplex f s := fun heq => hus (hps heq)
        simp [hus, hne]
  rw [← hval c₁, ← hval c₂, h]

/-- Straight-line cone homotopy to `0` on `ℂ`: `(τ, w) ↦ τ • w`. -/
noncomputable def p1b_cone0 : C(ℝ × ℂ, ℂ) :=
  ⟨fun p => p.1 • p.2, continuous_fst.smul continuous_snd⟩

lemma p1b_contDiff_cone0 (r : ℕ) : ContDiff ℝ r p1b_cone0 :=
  contDiff_fst.smul contDiff_snd

noncomputable def p1b_const1 : Simplex 1 ℂ := ContinuousMap.const (BarySimplex 1) (0 : ℂ)

noncomputable def p1b_const2 : Simplex 2 ℂ := ContinuousMap.const (BarySimplex 2) (0 : ℂ)

lemma p1b_boundary_const2 :
    boundary 1 (Finsupp.single p1b_const2 (1 : ℚ)) = Finsupp.single p1b_const1 (1 : ℚ) := by
  have hface : ∀ i : Fin 3, simplexFace p1b_const2 i = p1b_const1 := fun i => by
    ext t; rfl
  simp only [boundary, Finsupp.linearCombination_single, one_smul, hface]
  rw [Fin.sum_univ_three]
  norm_num

lemma p1b_pushChain_const_deg2_eq_zero {c : Chain 2 ℂ} (hc : boundary 1 c = 0) :
    pushChain (ContinuousMap.const ℂ (0 : ℂ)) c = 0 := by
  have hd_all : ∀ d : Chain 2 ℂ,
      pushChain (ContinuousMap.const ℂ (0 : ℂ)) d =
        (d.sum fun _ r => r) • Finsupp.single p1b_const2 (1 : ℚ) := by
    intro d
    induction d using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb =>
      rw [map_add, ha, hb, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), add_smul]
    | single s r =>
      rw [pushChain_single, Finsupp.sum_single_index rfl, Finsupp.smul_single, smul_eq_mul, mul_one]
      rfl
  let q : ℚ := c.sum fun _ r => r
  have hd : pushChain (ContinuousMap.const ℂ (0 : ℂ)) c = q • Finsupp.single p1b_const2 (1 : ℚ) :=
    hd_all c
  have hbd : boundary 1 (pushChain (ContinuousMap.const ℂ (0 : ℂ)) c) = 0 := by
    rw [boundary_pushChain, hc, map_zero]
  rw [hd, map_smul, p1b_boundary_const2, Finsupp.smul_single, smul_eq_mul, mul_one] at hbd
  have hq : q = 0 := by
    have h := congrArg (fun f : Chain 1 ℂ => f p1b_const1) hbd
    simpa using h
  rw [hd, hq, zero_smul]

/-- Degree-2 contractibility of `p1_U0`. -/
theorem p1_contract_U0_deg2 {c : Chain 2 (HSpace 1)}
    (hcX : ChainIn p1_U0 c) (hcS : IsSmoothChain c) (hcC : boundary 1 c = 0) :
    ∃ b : Chain 3 (HSpace 1), ChainIn p1_U0 b ∧ IsSmoothChain b ∧ boundary 2 b = c := by
  obtain ⟨c', hc'S, hc'push, _⟩ := p1_pullback_U0 hcX hcS
  have hc'C : boundary 1 c' = 0 := by
    apply p1b_pushChain_injective p1b_phi0_injective
    rw [← boundary_pushChain, hc'push, hcC, map_zero]
  have hprism := boundary_prism_add_prism_boundary p1b_cone0 c'
  rw [hc'C, map_zero, add_zero] at hprism
  have h1 : homotopyAt p1b_cone0 1 = ContinuousMap.id ℂ := by
    ext w; simp [homotopyAt, p1b_cone0]
  have h0 : homotopyAt p1b_cone0 0 = ContinuousMap.const ℂ (0 : ℂ) := by
    ext w; simp [homotopyAt, p1b_cone0]
  rw [h1, h0, pushChain_id, p1b_pushChain_const_deg2_eq_zero hc'C, sub_zero] at hprism
  let bC : Chain 3 ℂ := prism p1b_cone0 c'
  refine ⟨pushChain p1_phi0 bC, ?_, ?_, ?_⟩
  · exact chainIn_pushChain p1_phi0 (fun w _ => p1_phi0_mem_U0 w)
      (fun s _ t => Set.mem_univ (s t))
  · exact isSmoothChain_pushChain p1_contDiff_phi0 (isSmoothChain_prism p1b_contDiff_cone0 hc'S)
  · rw [boundary_pushChain, hprism, hc'push]

/-- Degree-2 contractibility of `p1_U1`. -/
theorem p1_contract_U1_deg2 {c : Chain 2 (HSpace 1)}
    (hcX : ChainIn p1_U1 c) (hcS : IsSmoothChain c) (hcC : boundary 1 c = 0) :
    ∃ b : Chain 3 (HSpace 1), ChainIn p1_U1 b ∧ IsSmoothChain b ∧ boundary 2 b = c := by
  obtain ⟨c', hc'S, hc'push, _⟩ := p1_pullback_U1 hcX hcS
  have hc'C : boundary 1 c' = 0 := by
    apply p1b_pushChain_injective p1b_phi1_injective
    rw [← boundary_pushChain, hc'push, hcC, map_zero]
  have hprism := boundary_prism_add_prism_boundary p1b_cone0 c'
  rw [hc'C, map_zero, add_zero] at hprism
  have h1 : homotopyAt p1b_cone0 1 = ContinuousMap.id ℂ := by
    ext w; simp [homotopyAt, p1b_cone0]
  have h0 : homotopyAt p1b_cone0 0 = ContinuousMap.const ℂ (0 : ℂ) := by
    ext w; simp [homotopyAt, p1b_cone0]
  rw [h1, h0, pushChain_id, p1b_pushChain_const_deg2_eq_zero hc'C, sub_zero] at hprism
  let bC : Chain 3 ℂ := prism p1b_cone0 c'
  refine ⟨pushChain p1_phi1 bC, ?_, ?_, ?_⟩
  · exact chainIn_pushChain p1_phi1 (fun z _ => p1_phi1_mem_U1 z)
      (fun s _ t => Set.mem_univ (s t))
  · exact isSmoothChain_pushChain p1_contDiff_phi1 (isSmoothChain_prism p1b_contDiff_cone0 hc'S)
  · rw [boundary_pushChain, hprism, hc'push]

/-! ### Part 3: Fundamental 2-Cycle `p1_Sfund = p1_D0 - p1_D1` -/

/-- Unit circle loop in `ℂ` parameterized by `t ↦ exp(2πi t₁)`. -/
noncomputable def p1b_loop : Simplex 1 ℂ :=
  ⟨fun t => Complex.exp ((2 * Real.pi * t.val 1 : ℝ) * Complex.I),
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp
        (continuous_const.mul ((continuous_apply (1 : Fin 2)).comp continuous_subtype_val))).mul
          continuous_const)⟩

/-- Inverse unit circle loop in `ℂ` parameterized by `t ↦ exp(-2πi t₁)`. -/
noncomputable def p1b_loopInv : Simplex 1 ℂ :=
  ⟨fun t => Complex.exp (((-(2 * Real.pi * t.val 1) : ℝ) : ℂ) * Complex.I),
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp
        (continuous_const.mul ((continuous_apply (1 : Fin 2)).comp continuous_subtype_val)).neg).mul
          continuous_const)⟩

noncomputable def p1b_loopExt (u : Param 1) : ℂ :=
  Complex.exp ((2 * Real.pi * u 0 : ℝ) * Complex.I)

noncomputable def p1b_loopInvExt (u : Param 1) : ℂ :=
  Complex.exp (((-(2 * Real.pi * u 0) : ℝ) : ℂ) * Complex.I)

lemma p1b_contDiff_loopExt (r : ℕ) : ContDiff ℝ r p1b_loopExt := by
  unfold p1b_loopExt
  have hu : ContDiff ℝ r (fun u : Param 1 => u 0) := contDiff_apply ℝ ℝ 0
  have hreal : ContDiff ℝ r (fun u : Param 1 => 2 * Real.pi * u 0) :=
    (contDiff_const (c := (2 * Real.pi : ℝ))).mul hu
  have harg : ContDiff ℝ r (fun u : Param 1 => ((2 * Real.pi * u 0 : ℝ) : ℂ) * Complex.I) :=
    (Complex.ofRealCLM.contDiff.comp hreal).mul contDiff_const
  exact harg.cexp

lemma p1b_contDiff_loopInvExt (r : ℕ) : ContDiff ℝ r p1b_loopInvExt := by
  unfold p1b_loopInvExt
  have hu : ContDiff ℝ r (fun u : Param 1 => u 0) := contDiff_apply ℝ ℝ 0
  have hreal : ContDiff ℝ r (fun u : Param 1 => -(2 * Real.pi * u 0)) :=
    ((contDiff_const (c := (2 * Real.pi : ℝ))).mul hu).neg
  have harg : ContDiff ℝ r (fun u : Param 1 => (((-(2 * Real.pi * u 0) : ℝ) : ℂ) * Complex.I)) :=
    (Complex.ofRealCLM.contDiff.comp hreal).mul contDiff_const
  exact harg.cexp

lemma p1b_isSmoothSimplex_loop : IsSmoothSimplex p1b_loop :=
  ⟨p1b_loopExt, p1b_contDiff_loopExt, fun _ => rfl⟩

lemma p1b_isSmoothSimplex_loopInv : IsSmoothSimplex p1b_loopInv :=
  ⟨p1b_loopInvExt, p1b_contDiff_loopInvExt, fun _ => rfl⟩

lemma p1b_isCycle_loop : IsCycle (Finsupp.single p1b_loop (1 : ℚ)) := by
  change boundary 0 (Finsupp.single p1b_loop (1 : ℚ)) = 0
  rw [boundary, Finsupp.linearCombination_single, one_smul, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one, Finsupp.single_neg]
  have hface : simplexFace p1b_loop 0 = simplexFace p1b_loop 1 := by
    ext t
    have ht0 : t.val 0 = 1 := by
      have hsum := t.property.2
      simpa using hsum
    have h0 : (_root_.stdSimplex.map (0 : Fin 2).succAbove t).val 1 = 1 := by
      change (FunOnFinite.linearMap ℝ ℝ (0 : Fin 2).succAbove t.val) 1 = 1
      rw [FunOnFinite.linearMap_apply_apply]
      rw [Finset.sum_eq_single (0 : Fin 1)]
      · exact ht0
      · intro k _ hk; exact absurd (Subsingleton.elim k 0) hk
      · intro h; simp at h
    have h1 : (_root_.stdSimplex.map (1 : Fin 2).succAbove t).val 1 = 0 := by
      change (FunOnFinite.linearMap ℝ ℝ (1 : Fin 2).succAbove t.val) 1 = 0
      rw [FunOnFinite.linearMap_apply_apply]
      apply Finset.sum_eq_zero
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      fin_cases k
      simp at hk
    change Complex.exp ((2 * Real.pi * (_root_.stdSimplex.map (0 : Fin 2).succAbove t).val 1 : ℝ) * Complex.I) =
      Complex.exp ((2 * Real.pi * (_root_.stdSimplex.map (1 : Fin 2).succAbove t).val 1 : ℝ) * Complex.I)
    rw [h0, h1]
    simp [Complex.exp_two_pi_mul_I]
  rw [hface, add_neg_cancel]

lemma p1b_isCycle_loopInv : IsCycle (Finsupp.single p1b_loopInv (1 : ℚ)) := by
  change boundary 0 (Finsupp.single p1b_loopInv (1 : ℚ)) = 0
  rw [boundary, Finsupp.linearCombination_single, one_smul, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one, Finsupp.single_neg]
  have hface : simplexFace p1b_loopInv 0 = simplexFace p1b_loopInv 1 := by
    ext t
    have ht0 : t.val 0 = 1 := by
      have hsum := t.property.2
      simpa using hsum
    have h0 : (_root_.stdSimplex.map (0 : Fin 2).succAbove t).val 1 = 1 := by
      change (FunOnFinite.linearMap ℝ ℝ (0 : Fin 2).succAbove t.val) 1 = 1
      rw [FunOnFinite.linearMap_apply_apply]
      rw [Finset.sum_eq_single (0 : Fin 1)]
      · exact ht0
      · intro k _ hk; exact absurd (Subsingleton.elim k 0) hk
      · intro h; simp at h
    have h1 : (_root_.stdSimplex.map (1 : Fin 2).succAbove t).val 1 = 0 := by
      change (FunOnFinite.linearMap ℝ ℝ (1 : Fin 2).succAbove t.val) 1 = 0
      rw [FunOnFinite.linearMap_apply_apply]
      apply Finset.sum_eq_zero
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      fin_cases k
      simp at hk
    change Complex.exp (((-(2 * Real.pi * (_root_.stdSimplex.map (0 : Fin 2).succAbove t).val 1) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((-(2 * Real.pi * (_root_.stdSimplex.map (1 : Fin 2).succAbove t).val 1) : ℝ) : ℂ) * Complex.I)
    rw [h0, h1]
    have h2pi : Complex.exp (((-(2 * Real.pi) : ℝ) : ℂ) * Complex.I) = 1 := by
      simp only [Complex.ofReal_neg, neg_mul, Complex.exp_neg]
      rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I, inv_one]
    simpa [mul_one, mul_zero, neg_zero] using h2pi
  rw [hface, add_neg_cancel]

/-- Coned unit disk chain in `ℂ` filling `p1b_loop`. -/
noncomputable def p1b_D0C : Chain 2 ℂ :=
  prism p1b_cone0 (Finsupp.single p1b_loop 1) + Finsupp.single p1b_const2 1

/-- Coned unit disk chain in `ℂ` filling `p1b_loopInv`. -/
noncomputable def p1b_D1C : Chain 2 ℂ :=
  prism p1b_cone0 (Finsupp.single p1b_loopInv 1) + Finsupp.single p1b_const2 1

lemma p1b_boundary_D0C :
    boundary 1 p1b_D0C = Finsupp.single p1b_loop 1 := by
  unfold p1b_D0C
  rw [map_add, boundary_prism_of_isCycle p1b_cone0 p1b_isCycle_loop, p1b_boundary_const2]
  have h1 : homotopyAt p1b_cone0 1 = ContinuousMap.id ℂ := by
    ext w; simp [homotopyAt, p1b_cone0]
  have h0 : homotopyAt p1b_cone0 0 = ContinuousMap.const ℂ (0 : ℂ) := by
    ext w; simp [homotopyAt, p1b_cone0]
  have hp0 : pushChain (homotopyAt p1b_cone0 0) (Finsupp.single p1b_loop (1 : ℚ)) =
      Finsupp.single p1b_const1 (1 : ℚ) := by
    rw [h0, pushChain_single]
    congr 1
  rw [h1, pushChain_id, hp0, sub_add_cancel]

lemma p1b_boundary_D1C :
    boundary 1 p1b_D1C = Finsupp.single p1b_loopInv 1 := by
  unfold p1b_D1C
  rw [map_add, boundary_prism_of_isCycle p1b_cone0 p1b_isCycle_loopInv, p1b_boundary_const2]
  have h1 : homotopyAt p1b_cone0 1 = ContinuousMap.id ℂ := by
    ext w; simp [homotopyAt, p1b_cone0]
  have h0 : homotopyAt p1b_cone0 0 = ContinuousMap.const ℂ (0 : ℂ) := by
    ext w; simp [homotopyAt, p1b_cone0]
  have hp0 : pushChain (homotopyAt p1b_cone0 0) (Finsupp.single p1b_loopInv (1 : ℚ)) =
      Finsupp.single p1b_const1 (1 : ℚ) := by
    rw [h0, pushChain_single]
    congr 1
  rw [h1, pushChain_id, hp0, sub_add_cancel]

/-- Northern hemisphere 2-chain `D_0 ⊆ p1_U0` in `CP^1`. -/
noncomputable def p1_D0 : Chain 2 (HSpace 1) :=
  pushChain p1_phi0 p1b_D0C

/-- Southern hemisphere 2-chain `D_1 ⊆ p1_U1` in `CP^1`. -/
noncomputable def p1_D1 : Chain 2 (HSpace 1) :=
  pushChain p1_phi1 p1b_D1C

/-- Fundamental 2-cycle `[CP^1] = D_0 - D_1`. -/
noncomputable def p1_Sfund : Chain 2 (HSpace 1) :=
  p1_D0 - p1_D1

lemma p1b_isSmoothSimplex_const2 : IsSmoothSimplex p1b_const2 :=
  ⟨fun _ => 0, fun _ => contDiff_const, fun _ => rfl⟩

lemma p1_chainIn_D0 : ChainIn p1_U0 p1_D0 :=
  chainIn_pushChain p1_phi0 (fun w _ => p1_phi0_mem_U0 w) (fun _ _ _ => Set.mem_univ _)

lemma p1_chainIn_D1 : ChainIn p1_U1 p1_D1 :=
  chainIn_pushChain p1_phi1 (fun z _ => p1_phi1_mem_U1 z) (fun _ _ _ => Set.mem_univ _)

lemma p1_isSmoothChain_D0 : IsSmoothChain p1_D0 := by
  refine isSmoothChain_pushChain p1_contDiff_phi0 ?_
  refine isSmoothChain_add ?_ (isSmoothChain_single p1b_isSmoothSimplex_const2 1)
  exact isSmoothChain_prism p1b_contDiff_cone0 (isSmoothChain_single p1b_isSmoothSimplex_loop 1)

lemma p1_isSmoothChain_D1 : IsSmoothChain p1_D1 := by
  refine isSmoothChain_pushChain p1_contDiff_phi1 ?_
  refine isSmoothChain_add ?_ (isSmoothChain_single p1b_isSmoothSimplex_const2 1)
  exact isSmoothChain_prism p1b_contDiff_cone0 (isSmoothChain_single p1b_isSmoothSimplex_loopInv 1)

lemma p1_boundary_D0 :
    boundary 1 p1_D0 = pushChain p1_phi0 (Finsupp.single p1b_loop 1) := by
  unfold p1_D0
  rw [boundary_pushChain, p1b_boundary_D0C]

lemma p1_boundary_D1 :
    boundary 1 p1_D1 = pushChain p1_phi0 (Finsupp.single p1b_loop 1) := by
  unfold p1_D1
  rw [boundary_pushChain, p1b_boundary_D1C, pushChain_single, pushChain_single]
  congr 1
  apply ContinuousMap.ext
  intro t
  change p1_phi1 (Complex.exp (((-(2 * Real.pi * t.val 1) : ℝ) : ℂ) * Complex.I)) =
    p1_phi0 (Complex.exp ((2 * Real.pi * t.val 1 : ℝ) * Complex.I))
  have hexp : Complex.exp (((-(2 * Real.pi * t.val 1) : ℝ) : ℂ) * Complex.I) =
      (Complex.exp ((2 * Real.pi * t.val 1 : ℝ) * Complex.I))⁻¹ := by
    rw [← Complex.exp_neg]
    congr 1
    simp [neg_mul]
  rw [hexp]
  exact p1_phi1_inv_eq_phi0 _ (Complex.exp_ne_zero _)

lemma p1_chainIn_Sfund : ChainIn CP1 p1_Sfund := by
  refine cs_chainIn_sub ?_ ?_
  · exact fun s hs t => (p1_chainIn_D0 s hs t).1
  · exact fun s hs t => (p1_chainIn_D1 s hs t).1

lemma p1_isSmoothChain_Sfund : IsSmoothChain p1_Sfund :=
  isSmoothChain_sub p1_isSmoothChain_D0 p1_isSmoothChain_D1

lemma p1_boundary_Sfund : boundary 1 p1_Sfund = 0 := by
  unfold p1_Sfund
  rw [map_sub, p1_boundary_D0, p1_boundary_D1, sub_self]

/-! ### Part 4: Fubini-Study 2-Form, General Curve Closedness and Nonzero Period -/

noncomputable def p1b_omegaFS_alt (P : HSpace 1) : (HSpace 1) [⋀^Fin 2]→ₗ[ℝ] ℂ :=
  AlternatingMap.mk
    { toFun := fun v =>
        ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2,
          P (i, j) * (v 0 (j, k) * v 1 (k, i) - v 1 (j, k) * v 0 (k, i))
      map_update_add' := fun v l x y => by
        fin_cases l
        · simp_rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          change P (i, j) * (Function.update v (0 : Fin 2) (x + y) 0 (j, k) *
              Function.update v (0 : Fin 2) (x + y) 1 (k, i) -
            Function.update v (0 : Fin 2) (x + y) 1 (j, k) *
              Function.update v (0 : Fin 2) (x + y) 0 (k, i)) =
            P (i, j) * (Function.update v (0 : Fin 2) x 0 (j, k) *
              Function.update v (0 : Fin 2) x 1 (k, i) -
            Function.update v (0 : Fin 2) x 1 (j, k) *
              Function.update v (0 : Fin 2) x 0 (k, i)) +
            P (i, j) * (Function.update v (0 : Fin 2) y 0 (j, k) *
              Function.update v (0 : Fin 2) y 1 (k, i) -
            Function.update v (0 : Fin 2) y 1 (j, k) *
              Function.update v (0 : Fin 2) y 0 (k, i))
          rw [Function.update_self, Function.update_self, Function.update_self,
            Function.update_of_ne (Fin.ne_of_val_ne Nat.one_ne_zero),
            Function.update_of_ne (Fin.ne_of_val_ne Nat.one_ne_zero),
            Function.update_of_ne (Fin.ne_of_val_ne Nat.one_ne_zero)]
          simp only [Pi.add_apply]
          ring
        · simp_rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          change P (i, j) * (Function.update v (1 : Fin 2) (x + y) 0 (j, k) *
              Function.update v (1 : Fin 2) (x + y) 1 (k, i) -
            Function.update v (1 : Fin 2) (x + y) 1 (j, k) *
              Function.update v (1 : Fin 2) (x + y) 0 (k, i)) =
            P (i, j) * (Function.update v (1 : Fin 2) x 0 (j, k) *
              Function.update v (1 : Fin 2) x 1 (k, i) -
            Function.update v (1 : Fin 2) x 1 (j, k) *
              Function.update v (1 : Fin 2) x 0 (k, i)) +
            P (i, j) * (Function.update v (1 : Fin 2) y 0 (j, k) *
              Function.update v (1 : Fin 2) y 1 (k, i) -
            Function.update v (1 : Fin 2) y 1 (j, k) *
              Function.update v (1 : Fin 2) y 0 (k, i))
          rw [Function.update_self, Function.update_self, Function.update_self,
            Function.update_of_ne (Fin.ne_of_val_ne Nat.zero_ne_one),
            Function.update_of_ne (Fin.ne_of_val_ne Nat.zero_ne_one),
            Function.update_of_ne (Fin.ne_of_val_ne Nat.zero_ne_one)]
          simp only [Pi.add_apply]
          ring
      map_update_smul' := fun v l r x => by
        fin_cases l
        · simp_rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          change P (i, j) * (Function.update v (0 : Fin 2) (r • x) 0 (j, k) *
              Function.update v (0 : Fin 2) (r • x) 1 (k, i) -
            Function.update v (0 : Fin 2) (r • x) 1 (j, k) *
              Function.update v (0 : Fin 2) (r • x) 0 (k, i)) =
            r • (P (i, j) * (Function.update v (0 : Fin 2) x 0 (j, k) *
              Function.update v (0 : Fin 2) x 1 (k, i) -
            Function.update v (0 : Fin 2) x 1 (j, k) *
              Function.update v (0 : Fin 2) x 0 (k, i)))
          rw [Function.update_self, Function.update_self,
            Function.update_of_ne (Fin.ne_of_val_ne Nat.one_ne_zero),
            Function.update_of_ne (Fin.ne_of_val_ne Nat.one_ne_zero)]
          simp only [Pi.smul_apply, Complex.real_smul]
          ring
        · simp_rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          change P (i, j) * (Function.update v (1 : Fin 2) (r • x) 0 (j, k) *
              Function.update v (1 : Fin 2) (r • x) 1 (k, i) -
            Function.update v (1 : Fin 2) (r • x) 1 (j, k) *
              Function.update v (1 : Fin 2) (r • x) 0 (k, i)) =
            r • (P (i, j) * (Function.update v (1 : Fin 2) x 0 (j, k) *
              Function.update v (1 : Fin 2) x 1 (k, i) -
            Function.update v (1 : Fin 2) x 1 (j, k) *
              Function.update v (1 : Fin 2) x 0 (k, i)))
          rw [Function.update_self, Function.update_self,
            Function.update_of_ne (Fin.ne_of_val_ne Nat.zero_ne_one),
            Function.update_of_ne (Fin.ne_of_val_ne Nat.zero_ne_one)]
          simp only [Pi.smul_apply, Complex.real_smul]
          ring }
    (fun v i j hij hne => by
      have hv01 : v 0 = v 1 := by
        fin_cases i <;> fin_cases j
        · exact absurd rfl hne
        · exact hij
        · exact hij.symm
        · exact absurd rfl hne
      simp [hv01])

noncomputable def p1b_omegaFS_calt (P : HSpace 1) : (HSpace 1) [⋀^Fin 2]→L[ℝ] ℂ :=
  (p1b_omegaFS_alt P).mkContinuous (16 * ‖P‖) fun v => by
    change ‖∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2,
      P (i, j) * (v 0 (j, k) * v 1 (k, i) - v 1 (j, k) * v 0 (k, i))‖ ≤
      16 * ‖P‖ * ∏ l : Fin 2, ‖v l‖
    rw [Fin.prod_univ_two]
    have hterm : ∀ i j k : Fin 2,
        ‖P (i, j) * (v 0 (j, k) * v 1 (k, i) - v 1 (j, k) * v 0 (k, i))‖ ≤
          2 * ‖P‖ * (‖v 0‖ * ‖v 1‖) := by
      intro i j k
      have hP : ‖P (i, j)‖ ≤ ‖P‖ := norm_le_pi_norm P (i, j)
      have hv01 : ‖v 0 (j, k)‖ ≤ ‖v 0‖ := norm_le_pi_norm (v 0) (j, k)
      have hv12 : ‖v 1 (k, i)‖ ≤ ‖v 1‖ := norm_le_pi_norm (v 1) (k, i)
      have hv11 : ‖v 1 (j, k)‖ ≤ ‖v 1‖ := norm_le_pi_norm (v 1) (j, k)
      have hv02 : ‖v 0 (k, i)‖ ≤ ‖v 0‖ := norm_le_pi_norm (v 0) (k, i)
      have hsub : ‖v 0 (j, k) * v 1 (k, i) - v 1 (j, k) * v 0 (k, i)‖ ≤ 2 * (‖v 0‖ * ‖v 1‖) := by
        calc
          ‖v 0 (j, k) * v 1 (k, i) - v 1 (j, k) * v 0 (k, i)‖
              ≤ ‖v 0 (j, k) * v 1 (k, i)‖ + ‖v 1 (j, k) * v 0 (k, i)‖ := norm_sub_le _ _
          _ = ‖v 0 (j, k)‖ * ‖v 1 (k, i)‖ + ‖v 1 (j, k)‖ * ‖v 0 (k, i)‖ := by
                rw [norm_mul, norm_mul]
          _ ≤ ‖v 0‖ * ‖v 1‖ + ‖v 1‖ * ‖v 0‖ := by gcongr
          _ = 2 * (‖v 0‖ * ‖v 1‖) := by ring
      calc
        ‖P (i, j) * (v 0 (j, k) * v 1 (k, i) - v 1 (j, k) * v 0 (k, i))‖
            = ‖P (i, j)‖ * ‖v 0 (j, k) * v 1 (k, i) - v 1 (j, k) * v 0 (k, i)‖ := norm_mul _ _
        _ ≤ ‖P‖ * (2 * (‖v 0‖ * ‖v 1‖)) := by gcongr
        _ = 2 * ‖P‖ * (‖v 0‖ * ‖v 1‖) := by ring
    calc
      ‖∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2,
          P (i, j) * (v 0 (j, k) * v 1 (k, i) - v 1 (j, k) * v 0 (k, i))‖
          ≤ ∑ i : Fin 2, ‖∑ j : Fin 2, ∑ k : Fin 2,
              P (i, j) * (v 0 (j, k) * v 1 (k, i) - v 1 (j, k) * v 0 (k, i))‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin 2, ∑ j : Fin 2, ‖∑ k : Fin 2,
              P (i, j) * (v 0 (j, k) * v 1 (k, i) - v 1 (j, k) * v 0 (k, i))‖ := by
            refine Finset.sum_le_sum fun i _ => norm_sum_le _ _
      _ ≤ ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2,
              ‖P (i, j) * (v 0 (j, k) * v 1 (k, i) - v 1 (j, k) * v 0 (k, i))‖ := by
            refine Finset.sum_le_sum fun i _ =>
              Finset.sum_le_sum fun j _ => norm_sum_le _ _
      _ ≤ ∑ _i : Fin 2, ∑ _j : Fin 2, ∑ _k : Fin 2, (2 * ‖P‖ * (‖v 0‖ * ‖v 1‖)) := by
            refine Finset.sum_le_sum fun i _ =>
              Finset.sum_le_sum fun j _ =>
                Finset.sum_le_sum fun k _ => hterm i j k
      _ = 16 * ‖P‖ * (‖v 0‖ * ‖v 1‖) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring

noncomputable def p1b_omegaFS_clm : HSpace 1 →L[ℝ] ((HSpace 1) [⋀^Fin 2]→L[ℝ] ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := p1b_omegaFS_calt
      map_add' := fun P₁ P₂ => by
        ext v
        change (∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2,
            (P₁ (i, j) + P₂ (i, j)) * (v 0 (j, k) * v 1 (k, i) - v 1 (j, k) * v 0 (k, i))) =
          (∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2,
            P₁ (i, j) * (v 0 (j, k) * v 1 (k, i) - v 1 (j, k) * v 0 (k, i))) +
          (∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2,
            P₂ (i, j) * (v 0 (j, k) * v 1 (k, i) - v 1 (j, k) * v 0 (k, i)))
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        ring
      map_smul' := fun r P => by
        ext v
        change (∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2,
            ((r : ℂ) * P (i, j)) * (v 0 (j, k) * v 1 (k, i) - v 1 (j, k) * v 0 (k, i))) =
          (r : ℂ) * ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2,
            P (i, j) * (v 0 (j, k) * v 1 (k, i) - v 1 (j, k) * v 0 (k, i))
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        ring }

/-- Fubini-Study 2-form `ω_FS` on `HSpace 1`. -/
noncomputable def p1_omegaFS : AmbientForm (HSpace 1) 2 :=
  fun P => p1b_omegaFS_clm P

lemma p1b_omegaFS_apply (P : HSpace 1) (v : Fin 2 → HSpace 1) :
    p1_omegaFS P v =
      ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2,
        P (i, j) * (v 0 (j, k) * v 1 (k, i) - v 1 (j, k) * v 0 (k, i)) := rfl

lemma p1_contDiff_omegaFS : ∀ r : ℕ, ContDiff ℝ r p1_omegaFS :=
  fun _ => p1b_omegaFS_clm.contDiff

lemma p1b_alt3_chart_eq_zero (α : (HChartSpace 1) [⋀^Fin 3]→L[ℝ] ℂ)
    (w : Fin 3 → HChartSpace 1) : α w = 0 := by
  let e₀ : HChartSpace 1 := fun _ => 1
  let e₁ : HChartSpace 1 := fun _ => Complex.I
  have hbasis : ∀ v : Fin 3 → HChartSpace 1, (∀ j, v j = e₀ ∨ v j = e₁) → α v = 0 := by
    intro v hv
    rcases hv 0 with h0 | h0 <;> rcases hv 1 with h1 | h1 <;> rcases hv 2 with h2 | h2
    · exact α.map_eq_zero_of_eq v (h0.trans h1.symm) (by decide)
    · exact α.map_eq_zero_of_eq v (h0.trans h1.symm) (by decide)
    · exact α.map_eq_zero_of_eq v (h0.trans h2.symm) (by decide)
    · exact α.map_eq_zero_of_eq v (h1.trans h2.symm) (by decide)
    · exact α.map_eq_zero_of_eq v (h1.trans h2.symm) (by decide)
    · exact α.map_eq_zero_of_eq v (h0.trans h2.symm) (by decide)
    · exact α.map_eq_zero_of_eq v (h0.trans h1.symm) (by decide)
    · exact α.map_eq_zero_of_eq v (h0.trans h1.symm) (by decide)
  have hdecomp : ∀ u : HChartSpace 1, u = (u 0).re • e₀ + (u 0).im • e₁ := by
    intro u
    funext i
    fin_cases i
    simp [e₀, e₁, Complex.real_smul, Complex.re_add_im]
  have hstep2 : ∀ v : Fin 3 → HChartSpace 1,
      (v 0 = e₀ ∨ v 0 = e₁) → (v 1 = e₀ ∨ v 1 = e₁) → α v = 0 := by
    intro v hv0 hv1
    have hupd : v = Function.update v 2 ((v 2 0).re • e₀ + (v 2 0).im • e₁) := by
      funext i
      by_cases hi : i = 2
      · subst hi; rw [Function.update_self, ← hdecomp (v 2)]
      · rw [Function.update_of_ne hi]
    rw [hupd, α.map_update_add, α.map_update_smul, α.map_update_smul]
    have ha : α (Function.update v 2 e₀) = 0 := hbasis _ fun j => by
      fin_cases j <;> dsimp
      · rw [Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2)]; exact hv0
      · rw [Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2)]; exact hv1
      · left; exact Function.update_self (2 : Fin 3) e₀ v
    have hb : α (Function.update v 2 e₁) = 0 := hbasis _ fun j => by
      fin_cases j <;> dsimp
      · rw [Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2)]; exact hv0
      · rw [Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2)]; exact hv1
      · right; exact Function.update_self (2 : Fin 3) e₁ v
    rw [ha, hb, smul_zero, smul_zero, add_zero]
  have hstep1 : ∀ v : Fin 3 → HChartSpace 1, (v 0 = e₀ ∨ v 0 = e₁) → α v = 0 := by
    intro v hv0
    have hupd : v = Function.update v 1 ((v 1 0).re • e₀ + (v 1 0).im • e₁) := by
      funext i
      by_cases hi : i = 1
      · subst hi; rw [Function.update_self, ← hdecomp (v 1)]
      · rw [Function.update_of_ne hi]
    rw [hupd, α.map_update_add, α.map_update_smul, α.map_update_smul]
    have ha : α (Function.update v 1 e₀) = 0 := by
      refine hstep2 _ ?_ (Or.inl (Function.update_self (1 : Fin 3) e₀ v))
      rw [Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1)]; exact hv0
    have hb : α (Function.update v 1 e₁) = 0 := by
      refine hstep2 _ ?_ (Or.inr (Function.update_self (1 : Fin 3) e₁ v))
      rw [Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1)]; exact hv0
    rw [ha, hb, smul_zero, smul_zero, add_zero]
  have hupd0 : w = Function.update w 0 ((w 0 0).re • e₀ + (w 0 0).im • e₁) := by
    funext i
    by_cases hi : i = 0
    · subst hi; rw [Function.update_self, ← hdecomp (w 0)]
    · rw [Function.update_of_ne hi]
  rw [hupd0, α.map_update_add, α.map_update_smul, α.map_update_smul]
  have ha : α (Function.update w 0 e₀) = 0 := hstep1 _ (Or.inl (Function.update_self (0 : Fin 3) e₀ w))
  have hb : α (Function.update w 0 e₁) = 0 := hstep1 _ (Or.inr (Function.update_self (0 : Fin 3) e₁ w))
  rw [ha, hb, smul_zero, smul_zero, add_zero]

/-- On `CP^1`, any smooth 2-form has vanishing period on the boundary of any smooth 3-chain. -/
theorem p1_period_boundary2_eq_zero
    {ω : AmbientForm (HSpace 1) 2} (hω : ∀ r : ℕ, ContDiff ℝ r ω)
    {b : Chain 3 (HSpace 1)} (hbX : ChainIn CP1 b) (hbS : IsSmoothChain b) :
    period ω (boundary 2 b) = 0 := by
  have hsingle : ∀ s : Simplex 3 (HSpace 1),
      (∀ t, s t ∈ CP1) → IsSmoothSimplex s →
      period ω (boundary 2 (Finsupp.single s 1)) = 0 := by
    intro s hsX hsS
    rw [stokes_simplex ω hω hsS]
    let g := simplexExtension s
    have hg_eq : g = Classical.choose hsS := by simp [g, simplexExtension, hsS]
    have hspec := Classical.choose_spec hsS
    have hg_diff : Differentiable ℝ g := by
      rw [hg_eq]; exact (hspec.1 1).differentiable one_ne_zero
    have hgX : ∀ t ∈ S_wp_hodge_conjecture.stdSimplex 3, g t ∈ CP1 := by
      intro t ht
      have h1 : g t = s (toBary t ht) := by
        rw [hg_eq]; simpa [toBary_succ] using hspec.2 (toBary t ht)
      rw [h1]
      exact hsX _
    have hfront : volume (S_wp_hodge_conjecture.stdSimplex 3 \
        interior (S_wp_hodge_conjecture.stdSimplex 3)) = 0 := by
      refine measure_mono_null ?_ ((convex_stdSimplex 3).addHaar_frontier volume)
      intro t ht
      exact ⟨subset_closure ht.1, ht.2⟩
    have hae : S_wp_hodge_conjecture.stdSimplex 3 =ᵐ[volume]
        interior (S_wp_hodge_conjecture.stdSimplex 3) := by
      rw [MeasureTheory.ae_eq_set]
      refine ⟨hfront, ?_⟩
      rw [Set.sdiff_eq_empty.mpr interior_subset, measure_empty]
    rw [setIntegral_congr_set hae]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
    obtain ⟨U, chartG, u₀, _, _, _, htan⟩ :=
      tangent_in_chart_range p1_smoothProj_CP1 hg_diff ht hgX
    choose w hw using fun i : Fin 3 => htan (Pi.single i (1 : ℝ))
    let D := fderiv ℝ (fun r => projPt (chartG r)) u₀
    let α : (HChartSpace 1) [⋀^Fin 3]→L[ℝ] ℂ :=
      (extDeriv ω (g t)).compContinuousLinearMap D
    have hfun : (fun i : Fin 3 => fderiv ℝ g t (Pi.single i (1 : ℝ))) = (fun i => D (w i)) :=
      funext hw
    change extDeriv ω (g t) (fun i => fderiv ℝ g t (Pi.single i (1 : ℝ))) = 0
    rw [hfun]
    exact p1b_alt3_chart_eq_zero α w
  have hsum_b : b = ∑ s ∈ b.support, (b s) • Finsupp.single s (1 : ℚ) := by
    conv_lhs => rw [← Finsupp.sum_single b]
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp [Finsupp.smul_single]
  rw [hsum_b, map_sum]
  have hper_sum : ∀ (S : Finset (Simplex 3 (HSpace 1)))
      (f : Simplex 3 (HSpace 1) → Chain 2 (HSpace 1)),
      period ω (∑ s ∈ S, f s) = ∑ s ∈ S, period ω (f s) := by
    intro S f
    classical
    induction S using Finset.induction_on with
    | empty => simp [period]
    | insert a S ha ih => rw [Finset.sum_insert ha, period_add, ih, Finset.sum_insert ha]
  rw [hper_sum]
  refine Finset.sum_eq_zero fun s hs => ?_
  have hne : b s ≠ 0 := Finsupp.mem_support_iff.mp hs
  rw [map_smul, period_smul, hsingle s (hbX s hne) (hbS s hne), mul_zero]

noncomputable def p1b_imStarCLM : ℂ →L[ℝ] (ℂ →L[ℝ] ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w =>
        LinearMap.toContinuousLinearMap
          { toFun := fun u => (((star w * u).im : ℝ) : ℂ)
            map_add' := fun u₁ u₂ => by simp [mul_add]
            map_smul' := fun r u => by
              simp only [Complex.real_smul, Complex.star_def, Complex.mul_im,
                Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
                Complex.ofReal_im, RingHom.id_apply]
              push_cast
              ring }
      map_add' := fun w₁ w₂ => by ext u; simp [add_mul]
      map_smul' := fun r w => by
        ext u
        simp only [Complex.real_smul, star_mul', Complex.star_def, Complex.conj_ofReal,
          Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
          Complex.ofReal_im, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
          AddHom.coe_mk, FunLike.coe_smul, Pi.smul_apply, RingHom.id_apply]
        push_cast
        ring }

noncomputable def p1b_ofSubsingletonCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : (E →L[ℝ] ℂ) →L[ℝ] (E [⋀^Fin 1]→L[ℝ] ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun L => ContinuousAlternatingMap.ofSubsingleton ℝ E ℂ (0 : Fin 1) L
      map_add' := fun L₁ L₂ => by ext v; simp
      map_smul' := fun r L => by ext v; simp }

noncomputable def p1b_etaC : AmbientForm ℂ 1 :=
  fun w => p1b_ofSubsingletonCLM
    (((Complex.I : ℂ) / ((1 + Complex.normSq w : ℝ) : ℂ)) • p1b_imStarCLM w)

lemma p1b_etaC_apply (w : ℂ) (v : Fin 1 → ℂ) :
    p1b_etaC w v =
      ((Complex.I : ℂ) / ((1 + Complex.normSq w : ℝ) : ℂ)) * (((star w * v 0).im : ℝ) : ℂ) := by
  simp [p1b_etaC, p1b_ofSubsingletonCLM, p1b_imStarCLM]

lemma p1b_contDiff_etaC_clm (r : ℕ) :
    ContDiff ℝ r (fun w : ℂ =>
      ((Complex.I : ℂ) / ((1 + Complex.normSq w : ℝ) : ℂ)) • p1b_imStarCLM w) := by
  have hden := p1b_contDiff_one_add_normSq r
  have hcoef : ContDiff ℝ r (fun w : ℂ => (Complex.I : ℂ) / ((1 + Complex.normSq w : ℝ) : ℂ)) :=
    contDiff_const.mul (ContDiff.inv hden p1b_one_add_normSq_ne_zero)
  exact hcoef.smul p1b_imStarCLM.contDiff

lemma p1b_contDiff_etaC (r : ℕ) : ContDiff ℝ r p1b_etaC :=
  (p1b_ofSubsingletonCLM (E := ℂ)).contDiff.comp (p1b_contDiff_etaC_clm r)

noncomputable def p1b_psi0_quarter : C(HSpace 1, ℂ) :=
  p1b_psi0 (1 / 4) (by norm_num)

lemma p1b_contDiff_psi0_quarter (r : ℕ) : ContDiff ℝ r p1b_psi0_quarter :=
  p1b_contDiff_psi0 (by norm_num) r

noncomputable def p1b_eta0 : AmbientForm (HSpace 1) 1 :=
  fun P => p1b_ofSubsingletonCLM
    ((((Complex.I : ℂ) / ((1 + Complex.normSq (p1b_psi0_quarter P) : ℝ) : ℂ)) •
        p1b_imStarCLM (p1b_psi0_quarter P)).comp
      (fderiv ℝ p1b_psi0_quarter P))

lemma p1b_eta0_apply (P : HSpace 1) (v : Fin 1 → HSpace 1) :
    p1b_eta0 P v = p1b_etaC (p1b_psi0_quarter P) (fun _ => fderiv ℝ p1b_psi0_quarter P (v 0)) := by
  simp [p1b_eta0, p1b_etaC, p1b_ofSubsingletonCLM, p1b_imStarCLM]

lemma p1b_contDiff_eta0 (r : ℕ) : ContDiff ℝ r p1b_eta0 := by
  have h1 : ContDiff ℝ r (fun P : HSpace 1 =>
      ((Complex.I : ℂ) / ((1 + Complex.normSq (p1b_psi0_quarter P) : ℝ) : ℂ)) •
        p1b_imStarCLM (p1b_psi0_quarter P)) :=
    (p1b_contDiff_etaC_clm r).comp (p1b_contDiff_psi0_quarter r)
  have h2 : ContDiff ℝ r (fderiv ℝ p1b_psi0_quarter) :=
    (p1b_contDiff_psi0_quarter (r + 1)).fderiv_right (by norm_num)
  have hcomp : ContDiff ℝ r (fun P : HSpace 1 =>
      (((Complex.I : ℂ) / ((1 + Complex.normSq (p1b_psi0_quarter P) : ℝ) : ℂ)) •
        p1b_imStarCLM (p1b_psi0_quarter P)).comp (fderiv ℝ p1b_psi0_quarter P)) :=
    (ContinuousLinearMap.compL ℝ (HSpace 1) ℂ ℂ).isBoundedBilinearMap.contDiff.comp (h1.prodMk h2)
  exact p1b_ofSubsingletonCLM.contDiff.comp hcomp

lemma p1b_phi0_re00_gt_quarter {w : ℂ} (hw : ‖w‖ ≤ 1) :
    (1 / 4 : ℝ) < (p1_phi0 w (0, 0)).re := by
  have hnsq : Complex.normSq w ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg w]
  have hre : (p1_phi0 w (0, 0)).re = 1 / (1 + Complex.normSq w) := by
    change (projPt ![1, w] (0, 0)).re = 1 / (1 + Complex.normSq w)
    simp only [projPt]
    rw [p1b_normSum_phi0]
    simp only [Matrix.cons_val_zero, star_one, mul_one, one_div, ← Complex.ofReal_inv,
      Complex.ofReal_re]
  rw [hre]
  have hpos : (0 : ℝ) < 1 + Complex.normSq w := by linarith [Complex.normSq_nonneg w]
  rw [lt_div_iff₀ hpos]
  linarith

lemma p1b_psi0_quarter_phi0 {w : ℂ} (hw : (1 / 4 : ℝ) < (p1_phi0 w (0, 0)).re) :
    p1b_psi0_quarter (p1_phi0 w) = w := by
  have h1 := (p1b_psi0_phi0_inv (δ := 1 / 4) (by norm_num) (p1_phi0_mem_U0 w) hw.le).1
  exact p1b_phi0_injective h1

lemma p1b_pullback_eta0_eq_etaC {w : ℂ} (hw : (1 / 4 : ℝ) < (p1_phi0 w (0, 0)).re) :
    (p1b_eta0 (p1_phi0 w)).compContinuousLinearMap (fderiv ℝ p1_phi0 w) = p1b_etaC w := by
  let W : Set ℂ := {z : ℂ | (1 / 4 : ℝ) < (p1_phi0 z (0, 0)).re}
  have hW_open : IsOpen W :=
    isOpen_lt continuous_const
      (Complex.continuous_re.comp ((continuous_apply (0, 0)).comp p1_phi0.continuous))
  have hcomp : p1b_psi0_quarter ∘ p1_phi0 =ᶠ[nhds w] id := by
    filter_upwards [hW_open.mem_nhds hw] with z hz
    exact p1b_psi0_quarter_phi0 hz
  have hdiff_psi : DifferentiableAt ℝ p1b_psi0_quarter (p1_phi0 w) :=
    ((p1b_contDiff_psi0_quarter 1).differentiable one_ne_zero) _
  have hdiff_phi : DifferentiableAt ℝ p1_phi0 w :=
    ((p1_contDiff_phi0 1).differentiable one_ne_zero) _
  have hchain : (fderiv ℝ p1b_psi0_quarter (p1_phi0 w)).comp (fderiv ℝ p1_phi0 w) =
      ContinuousLinearMap.id ℝ ℂ := by
    have h1 := (hdiff_psi.hasFDerivAt.comp w hdiff_phi.hasFDerivAt).fderiv
    rw [← h1, hcomp.fderiv_eq, fderiv_id]
  ext v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, p1b_eta0_apply,
    p1b_psi0_quarter_phi0 hw]
  have hv0 : fderiv ℝ p1b_psi0_quarter (p1_phi0 w) (fderiv ℝ p1_phi0 w (v 0)) = v 0 := by
    have := congrArg (fun f : ℂ →L[ℝ] ℂ => f (v 0)) hchain
    simpa using this
  have hv_eq : (fun _ : Fin 1 => v 0) = v := funext fun i => by fin_cases i; rfl
  dsimp only [Function.comp_apply]
  rw [hv0, hv_eq]

lemma p1b_extDeriv_eta0_eq_etaC {w : ℂ} (hw : (1 / 4 : ℝ) < (p1_phi0 w (0, 0)).re)
    (v : Fin 2 → ℂ) :
    extDeriv p1b_eta0 (p1_phi0 w) (fun i => fderiv ℝ p1_phi0 w (v i)) =
      extDeriv p1b_etaC w v := by
  let W : Set ℂ := {z : ℂ | (1 / 4 : ℝ) < (p1_phi0 z (0, 0)).re}
  have hW_open : IsOpen W :=
    isOpen_lt continuous_const
      (Complex.continuous_re.comp ((continuous_apply (0, 0)).comp p1_phi0.continuous))
  have hpb := extDeriv_pullback (𝕜 := ℝ) (r := (2 : ℕ))
    (((p1b_contDiff_eta0 1).differentiable one_ne_zero) (p1_phi0 w))
    (p1_contDiff_phi0 2).contDiffAt (by norm_num)
  have hpb_val := congrArg (fun φ : ℂ [⋀^Fin 2]→L[ℝ] ℂ => φ v) hpb
  change extDeriv (fun z => (p1b_eta0 (p1_phi0 z)).compContinuousLinearMap (fderiv ℝ p1_phi0 z)) w v =
    extDeriv p1b_eta0 (p1_phi0 w) (fun i => fderiv ℝ p1_phi0 w (v i)) at hpb_val
  rw [← hpb_val]
  have hev : (fun z => (p1b_eta0 (p1_phi0 z)).compContinuousLinearMap (fderiv ℝ p1_phi0 z)) =ᶠ[nhds w]
      p1b_etaC := by
    filter_upwards [hW_open.mem_nhds hw] with z hz
    exact p1b_pullback_eta0_eq_etaC hz
  have hdiff1 : DifferentiableAt ℝ
      (fun z => (p1b_eta0 (p1_phi0 z)).compContinuousLinearMap (fderiv ℝ p1_phi0 z)) w :=
    (Filter.EventuallyEq.differentiableAt_iff hev).mpr
      (((p1b_contDiff_etaC 1).differentiable one_ne_zero) w)
  have hdiff2 : DifferentiableAt ℝ p1b_etaC w :=
    ((p1b_contDiff_etaC 1).differentiable one_ne_zero) w
  rw [extDeriv_apply hdiff1, extDeriv_apply hdiff2]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hev_i : (fun x => ((p1b_eta0 (p1_phi0 x)).compContinuousLinearMap (fderiv ℝ p1_phi0 x))
      (i.removeNth v)) =ᶠ[nhds w] (fun x => p1b_etaC x (i.removeNth v)) :=
    hev.mono fun x hx => congrArg (fun φ : ℂ [⋀^Fin 1]→L[ℝ] ℂ => φ (i.removeNth v)) hx
  rw [hev_i.fderiv_eq]

lemma p1b_extDeriv_etaC_basis (w : ℂ) :
    extDeriv p1b_etaC w ![1, Complex.I] =
      (2 * Complex.I) / ((1 + Complex.normSq w : ℝ) : ℂ) ^ 2 := by
  have hdiff : DifferentiableAt ℝ p1b_etaC w :=
    ((p1b_contDiff_etaC 1).differentiable one_ne_zero) w
  rw [extDeriv_apply hdiff, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  let conj : ℂ →L[ℝ] ℂ := Complex.conjCLE
  let D : ℂ → ℂ := fun x => (1 : ℂ) + x * conj x
  have hD_val : ∀ x : ℂ, D x = ((1 + Complex.normSq x : ℝ) : ℂ) := fun x => by
    simp [D, conj, Complex.mul_conj]
  have hD_has : ∀ u : ℂ, HasFDerivAt D
      (w • conj + (star w) • ContinuousLinearMap.id ℝ ℂ) w := fun _ => by
    have hid := (hasFDerivAt_id (𝕜 := ℝ) w).mul conj.hasFDerivAt
    simpa [D, conj] using hid.const_add (1 : ℂ)
  have hD_ne : D w ≠ 0 := by rw [hD_val]; exact p1b_one_add_normSq_ne_zero w
  have hf0 : (fun x => p1b_etaC x ((0 : Fin 2).removeNth ![1, Complex.I])) =
      fun x => Complex.I * ((x.re : ℂ) * (D x)⁻¹) := by
    funext x
    rw [p1b_etaC_apply, ← hD_val x]
    have hrm : ((0 : Fin 2).removeNth ![1, Complex.I]) 0 = Complex.I := rfl
    rw [hrm]
    have him : (star x * Complex.I).im = x.re := by simp [Complex.mul_im]
    rw [him]
    ring
  have hf1 : (fun x => p1b_etaC x ((1 : Fin 2).removeNth ![1, Complex.I])) =
      fun x => Complex.I * (((-x.im : ℝ) : ℂ) * (D x)⁻¹) := by
    funext x
    rw [p1b_etaC_apply, ← hD_val x]
    have hrm : ((1 : Fin 2).removeNth ![1, Complex.I]) 0 = (1 : ℂ) := rfl
    rw [hrm]
    have him : (star x * (1 : ℂ)).im = -x.im := by simp
    rw [him]
    ring
  let Lre : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.reCLM
  let Lim : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp (-Complex.imCLM)
  have hD' : fderiv ℝ D w 1 = 2 * (w.re : ℂ) ∧ fderiv ℝ D w Complex.I = 2 * (w.im : ℂ) := by
    have hd := (hD_has 1).fderiv
    constructor
    · have := congrArg (fun L : ℂ →L[ℝ] ℂ => L 1) hd
      simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul] at this
      have hconj1 : conj 1 = (1 : ℂ) := by simp [conj]
      rw [hconj1, mul_one] at this
      rw [this, Complex.star_def]
      simp only [Complex.ext_iff, Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im]
      constructor <;> (simp; try ring)
    · have := congrArg (fun L : ℂ →L[ℝ] ℂ => L Complex.I) hd
      simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul] at this
      have hconjI : conj Complex.I = -Complex.I := by simp [conj]
      rw [hconjI] at this
      rw [this, Complex.star_def]
      have hre : (w : ℂ) - star w = 2 * (w.im : ℂ) * Complex.I := by
        simpa [Complex.star_def] using Complex.sub_conj w
      rw [mul_comm ((starRingEnd ℂ) w) Complex.I]
      calc
        w * -Complex.I + Complex.I * (starRingEnd ℂ) w
            = Complex.I * ((starRingEnd ℂ) w - w) := by ring
        _ = Complex.I * (-((w : ℂ) - (starRingEnd ℂ) w)) := by ring
        _ = Complex.I * (-(2 * (w.im : ℂ) * Complex.I)) := by rw [← Complex.star_def, hre]
        _ = 2 * (w.im : ℂ) := by
              rw [mul_neg, mul_comm Complex.I _, mul_assoc, Complex.I_mul_I]
              ring
  have hinv_diff : DifferentiableAt ℝ (fun x => (D x)⁻¹) w :=
    ((differentiableAt_inv (𝕜 := ℂ) hD_ne).restrictScalars ℝ).comp w (hD_has 1).differentiableAt
  have hinv_fd : ∀ u : ℂ, fderiv ℝ (fun x => (D x)⁻¹) w u = -(fderiv ℝ D w u) / (D w) ^ 2 := by
    intro u
    have h1 := ((hasFDerivAt_inv (𝕜 := ℂ) hD_ne).restrictScalars ℝ).comp w (hD_has 1)
    change fderiv ℝ ((fun x : ℂ => x⁻¹) ∘ D) w u = _
    rw [h1.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, (hD_has 1).fderiv]
    ring
  have h0 : fderiv ℝ (fun x => p1b_etaC x ((0 : Fin 2).removeNth ![1, Complex.I])) w 1 =
      Complex.I * (D w - (w.re : ℂ) * (2 * (w.re : ℂ))) / (D w) ^ 2 := by
    rw [hf0]
    have hd := (Lre.hasFDerivAt.mul hinv_diff.hasFDerivAt).const_mul Complex.I
    have hval := congrArg (fun L : ℂ →L[ℝ] ℂ => L 1) hd.fderiv
    change fderiv ℝ (fun x => Complex.I * ((x.re : ℂ) * (D x)⁻¹)) w 1 = _ at hval
    rw [hval]
    simp only [smul_apply, add_apply,
      Lre, ContinuousLinearMap.comp_apply,
      Complex.reCLM_apply, Complex.one_re, Complex.ofRealCLM_apply, Complex.ofReal_one,
      smul_eq_mul, mul_one, hinv_fd, hD'.1]
    field_simp [hD_ne]
    ring
  have h1 : fderiv ℝ (fun x => p1b_etaC x ((1 : Fin 2).removeNth ![1, Complex.I])) w Complex.I =
      Complex.I * (-D w + (w.im : ℂ) * (2 * (w.im : ℂ))) / (D w) ^ 2 := by
    rw [hf1]
    have hd := (Lim.hasFDerivAt.mul hinv_diff.hasFDerivAt).const_mul Complex.I
    have hval := congrArg (fun L : ℂ →L[ℝ] ℂ => L Complex.I) hd.fderiv
    change fderiv ℝ (fun x => Complex.I * (((-x.im : ℝ) : ℂ) * (D x)⁻¹)) w Complex.I = _ at hval
    rw [hval]
    simp only [smul_apply, add_apply,
      Lim, ContinuousLinearMap.comp_apply,
      neg_apply, Complex.imCLM_apply, Complex.I_im,
      Complex.ofRealCLM_apply, Complex.ofReal_neg, Complex.ofReal_one,
      smul_eq_mul, hinv_fd, hD'.2]
    field_simp [hD_ne]
    ring
  rw [h0, h1, hD_val w]
  have hDw : ((1 + Complex.normSq w : ℝ) : ℂ) = 1 + (w.re : ℂ) ^ 2 + (w.im : ℂ) ^ 2 := by
    rw [Complex.normSq_apply]
    push_cast
    ring
  rw [hDw]
  have hne' : (1 + (w.re : ℂ) ^ 2 + (w.im : ℂ) ^ 2) ≠ 0 := by
    rw [← hDw]; exact p1b_one_add_normSq_ne_zero w
  field_simp [hne']
  ring

lemma p1b_fderiv_phi0 (w u : ℂ) :
    let D : ℂ := ((1 + Complex.normSq w : ℝ) : ℂ)
    let dD : ℂ := u * star w + w * star u
    fderiv ℝ p1_phi0 w u = fun ij => match ij with
      | (0, 0) => -dD / D ^ 2
      | (0, 1) => (star u * D - star w * dD) / D ^ 2
      | (1, 0) => (u * D - w * dD) / D ^ 2
      | (1, 1) => ((dD * D - (w * star w) * dD) / D ^ 2) := by
  intro D dD
  let conj : ℂ →L[ℝ] ℂ := Complex.conjCLE
  let fD : ℂ → ℂ := fun x => 1 + x * conj x
  have hfD_val : ∀ x : ℂ, fD x = ((1 + Complex.normSq x : ℝ) : ℂ) := fun x => by
    simp [fD, conj, Complex.mul_conj]
  have hfD_has : HasFDerivAt fD
      (w • conj + (star w) • ContinuousLinearMap.id ℝ ℂ) w := by
    have hid := (hasFDerivAt_id (𝕜 := ℝ) w).mul conj.hasFDerivAt
    simpa [fD, conj] using hid.const_add (1 : ℂ)
  have hfD_ne : fD w ≠ 0 := by rw [hfD_val]; exact p1b_one_add_normSq_ne_zero w
  have hfD_fd : fderiv ℝ fD w u = dD := by
    rw [hfD_has.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, dD]
    have hcu : conj u = star u := rfl
    rw [hcu]
    ring
  have hinv_has := ((hasFDerivAt_inv hfD_ne).restrictScalars ℝ).comp w hfD_has
  have hinv_fd : fderiv ℝ ((fun x : ℂ => x⁻¹) ∘ fD) w u = -dD / D ^ 2 := by
    rw [hinv_has.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    have hfd : (w • conj + star w • ContinuousLinearMap.id ℝ ℂ) u = dD := by
      simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, dD]
      have hcu : conj u = star u := rfl
      rw [hcu]
      ring
    rw [hfd, hfD_val w]
    change dD * -(D ^ 2)⁻¹ = -dD / D ^ 2
    ring
  have hdiff : DifferentiableAt ℝ p1_phi0 w :=
    ((p1_contDiff_phi0 1).differentiable one_ne_zero) w
  funext ⟨i, j⟩
  have hpi : fderiv ℝ p1_phi0 w u (i, j) = fderiv ℝ (fun x => p1_phi0 x (i, j)) w u := by
    have hcomp := ((ContinuousLinearMap.proj (R := ℝ) (i, j) : HSpace 1 →L[ℝ] ℂ).hasFDerivAt.comp w
      hdiff.hasFDerivAt).fderiv
    exact congrArg (fun L : ℂ →L[ℝ] ℂ => L u) hcomp.symm
  rw [hpi]
  fin_cases i <;> fin_cases j <;> dsimp
  · have heq : (fun x => p1_phi0 x (0, 0)) = (fun x : ℂ => x⁻¹) ∘ fD := by
      funext x
      change projPt ![1, x] (0, 0) = (fD x)⁻¹
      simp only [projPt]
      rw [p1b_normSum_phi0, hfD_val]
      simp
    rw [heq, hinv_fd]
  · have heq : (fun x => p1_phi0 x (0, 1)) = fun x => conj x * ((fun y : ℂ => y⁻¹) ∘ fD) x := by
      funext x
      change projPt ![1, x] (0, 1) = star x * (fD x)⁻¹
      simp only [projPt]
      rw [p1b_normSum_phi0, hfD_val]
      simp [div_eq_mul_inv]
    rw [heq]
    have hd := (conj.hasFDerivAt.mul hinv_has).fderiv
    have hval := congrArg (fun L : ℂ →L[ℝ] ℂ => L u) hd
    change fderiv ℝ (fun x => conj x * ((fun y : ℂ => y⁻¹) ∘ fD) x) w u = _ at hval
    rw [hval]
    simp only [add_apply, smul_apply, smul_eq_mul]
    rw [← hinv_has.fderiv, hinv_fd]
    dsimp only [Function.comp_apply]
    rw [hfD_val w]
    have hcw : conj w = star w := rfl
    have hcu : conj u = star u := rfl
    rw [hcw, hcu]
    change star w * (-dD / D ^ 2) + D⁻¹ * star u = (star u * D - star w * dD) / D ^ 2
    have hDne : D ≠ 0 := p1b_one_add_normSq_ne_zero w
    field_simp [hDne]
    ring
  · have heq : (fun x => p1_phi0 x (1, 0)) = fun x => x * ((fun y : ℂ => y⁻¹) ∘ fD) x := by
      funext x
      change projPt ![1, x] (1, 0) = x * (fD x)⁻¹
      simp only [projPt]
      rw [p1b_normSum_phi0, hfD_val]
      simp [div_eq_mul_inv]
    rw [heq]
    have hd := ((hasFDerivAt_id (𝕜 := ℝ) w).mul hinv_has).fderiv
    have hval := congrArg (fun L : ℂ →L[ℝ] ℂ => L u) hd
    change fderiv ℝ (fun x => x * ((fun y : ℂ => y⁻¹) ∘ fD) x) w u = _ at hval
    rw [hval]
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    rw [← hinv_has.fderiv, hinv_fd]
    dsimp only [Function.comp_apply]
    rw [hfD_val w]
    change w * (-dD / D ^ 2) + D⁻¹ * u = (u * D - w * dD) / D ^ 2
    have hDne : D ≠ 0 := p1b_one_add_normSq_ne_zero w
    field_simp [hDne]
    ring
  · have heq : (fun x => p1_phi0 x (1, 1)) =
        fun x => (x * conj x) * ((fun y : ℂ => y⁻¹) ∘ fD) x := by
      funext x
      change projPt ![1, x] (1, 1) = (x * star x) * (fD x)⁻¹
      simp only [projPt]
      rw [p1b_normSum_phi0, hfD_val]
      simp [div_eq_mul_inv]
    rw [heq]
    have hmul : HasFDerivAt (fun x => x * conj x)
        (w • conj + (star w) • ContinuousLinearMap.id ℝ ℂ) w :=
      (hasFDerivAt_id (𝕜 := ℝ) w).mul conj.hasFDerivAt
    have hd := (hmul.mul hinv_has).fderiv
    have hval := congrArg (fun L : ℂ →L[ℝ] ℂ => L u) hd
    change fderiv ℝ (fun x => (x * conj x) * ((fun y : ℂ => y⁻¹) ∘ fD) x) w u = _ at hval
    rw [hval]
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    rw [← hinv_has.fderiv, hinv_fd]
    dsimp only [Function.comp_apply]
    rw [hfD_val w]
    have hcw : conj w = star w := rfl
    have hcu : conj u = star u := rfl
    rw [hcw, hcu]
    have hDne : ((1 + Complex.normSq w : ℝ) : ℂ) ≠ 0 := p1b_one_add_normSq_ne_zero w
    dsimp only [D, dD]
    simp only [Complex.star_def]
    field_simp [hDne]
    ring

lemma p1b_omegaFS_phi0_basis (w : ℂ) :
    p1_omegaFS (p1_phi0 w) (fun i => fderiv ℝ p1_phi0 w (![1, Complex.I] i)) =
      (2 * Complex.I) / ((1 + Complex.normSq w : ℝ) : ℂ) ^ 2 := by
  let D : ℂ := ((1 + Complex.normSq w : ℝ) : ℂ)
  have hD_ne : D ≠ 0 := p1b_one_add_normSq_ne_zero w
  have hP00 : p1_phi0 w (0, 0) = 1 / D := by
    change projPt ![1, w] (0, 0) = 1 / D
    simp only [projPt]
    rw [p1b_normSum_phi0]
    simp [D]
  have hP01 : p1_phi0 w (0, 1) = star w / D := by
    change projPt ![1, w] (0, 1) = star w / D
    simp only [projPt]
    rw [p1b_normSum_phi0]
    simp [D]
  have hP10 : p1_phi0 w (1, 0) = w / D := by
    change projPt ![1, w] (1, 0) = w / D
    simp only [projPt]
    rw [p1b_normSum_phi0]
    simp [D]
  have hP11 : p1_phi0 w (1, 1) = (w * star w) / D := by
    change projPt ![1, w] (1, 1) = (w * star w) / D
    simp only [projPt]
    rw [p1b_normSum_phi0]
    simp [D]
  have hA := p1b_fderiv_phi0 w 1
  have hB := p1b_fderiv_phi0 w Complex.I
  rw [p1b_omegaFS_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, hA, hB,
    hP00, hP01, hP10, hP11]
  simp only [star_one, one_mul, mul_one, Complex.star_def, Complex.conj_I]
  dsimp only [D]
  rcases w with ⟨x, y⟩
  have hw_eq : ({ re := x, im := y } : ℂ) = (x : ℂ) + (y : ℂ) * Complex.I := by
    simp [Complex.ext_iff]
  have hsw_eq : (starRingEnd ℂ) ({ re := x, im := y } : ℂ) = (x : ℂ) - (y : ℂ) * Complex.I := by
    simp [Complex.ext_iff]
  have hnsq_eq : ((Complex.normSq ({ re := x, im := y } : ℂ) : ℝ) : ℂ) =
      (x : ℂ) ^ 2 + (y : ℂ) ^ 2 := by
    rw [Complex.normSq_apply]
    simp only [Complex.ofReal_add, Complex.ofReal_mul]
    ring
  have hD_ne' : (1 + ((x : ℂ) ^ 2 + (y : ℂ) ^ 2)) ≠ 0 := by
    rw [← hnsq_eq, ← Complex.ofReal_one, ← Complex.ofReal_add]
    exact hD_ne
  push_cast
  rw [hnsq_eq, hsw_eq, hw_eq]
  field_simp [hD_ne']
  ring_nf
  simp only [Complex.I_sq]
  ring

lemma p1b_alt2_complex_eq_of_basis {α β : ℂ [⋀^Fin 2]→L[ℝ] ℂ}
    (h : α ![1, Complex.I] = β ![1, Complex.I]) (v : Fin 2 → ℂ) :
    α v = β v := by
  have hdecomp : ∀ u : ℂ, u = (u.re : ℝ) • (1 : ℂ) + (u.im : ℝ) • Complex.I := fun u => by
    simp [Complex.real_smul, Complex.re_add_im]
  have hval : ∀ γ : ℂ [⋀^Fin 2]→L[ℝ] ℂ,
      γ v = ((v 0).re * (v 1).im - (v 0).im * (v 1).re) • γ ![1, Complex.I] := by
    intro γ
    have hv0 : v = Function.update v 0 (((v 0).re : ℝ) • (1 : ℂ) + ((v 0).im : ℝ) • Complex.I) := by
      funext i; fin_cases i
      · exact hdecomp (v 0)
      · simp
    conv_lhs => rw [hv0]
    rw [γ.map_update_add, γ.map_update_smul, γ.map_update_smul]
    have hsplit : ∀ a : ℂ,
        γ (Function.update v 0 a) =
          (v 1).re • γ ![a, 1] + (v 1).im • γ ![a, Complex.I] := by
      intro a
      have hv1 : Function.update v 0 a =
          Function.update (Function.update v 0 a) 1
            (((v 1).re : ℝ) • (1 : ℂ) + ((v 1).im : ℝ) • Complex.I) := by
        funext i; fin_cases i
        · simp [Function.update_of_ne]
        · change Function.update v 0 a (1 : Fin 2) =
            Function.update (Function.update v 0 a) 1
              (((v 1).re : ℝ) • (1 : ℂ) + ((v 1).im : ℝ) • Complex.I) (1 : Fin 2)
          rw [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
          exact hdecomp (v 1)
      rw [hv1, γ.map_update_add, γ.map_update_smul, γ.map_update_smul]
      have ha1 : Function.update (Function.update v 0 a) 1 (1 : ℂ) = ![a, 1] := by
        funext i; fin_cases i <;> simp
      have ha2 : Function.update (Function.update v 0 a) 1 Complex.I = ![a, Complex.I] := by
        funext i; fin_cases i <;> simp
      rw [ha1, ha2]
    rw [hsplit 1, hsplit Complex.I]
    have hz1 : γ ![1, 1] = 0 := γ.map_eq_zero_of_eq ![1, 1] (i := 0) (j := 1) rfl (by decide)
    have hz2 : γ ![Complex.I, Complex.I] = 0 :=
      γ.map_eq_zero_of_eq ![Complex.I, Complex.I] (i := 0) (j := 1) rfl (by decide)
    have hflip : γ ![Complex.I, 1] = -γ ![1, Complex.I] := by
      have h0 : γ ![1 + Complex.I, 1 + Complex.I] = 0 :=
        γ.map_eq_zero_of_eq ![1 + Complex.I, 1 + Complex.I] (i := 0) (j := 1) rfl (by decide)
      have hs : ![1 + Complex.I, 1 + Complex.I] =
          Function.update ![1 + Complex.I, 1 + Complex.I] 0 ((1 : ℂ) + Complex.I) := by
        funext i; fin_cases i <;> simp
      have hs0 : Function.update ![1 + Complex.I, 1 + Complex.I] 0 1 =
          Function.update ![1, 1 + Complex.I] 1 ((1 : ℂ) + Complex.I) := by
        funext i; fin_cases i <;> simp
      have hs1 : Function.update ![1 + Complex.I, 1 + Complex.I] 0 Complex.I =
          Function.update ![Complex.I, 1 + Complex.I] 1 ((1 : ℂ) + Complex.I) := by
        funext i; fin_cases i <;> simp
      have e1 : Function.update ![1, 1 + Complex.I] 1 1 = ![1, 1] := by funext i; fin_cases i <;> simp
      have e2 : Function.update ![1, 1 + Complex.I] 1 Complex.I = ![1, Complex.I] := by
        funext i; fin_cases i <;> simp
      have e3 : Function.update ![Complex.I, 1 + Complex.I] 1 1 = ![Complex.I, 1] := by
        funext i; fin_cases i <;> simp
      have e4 : Function.update ![Complex.I, 1 + Complex.I] 1 Complex.I = ![Complex.I, Complex.I] := by
        funext i; fin_cases i <;> simp
      rw [hs, γ.map_update_add, hs0, hs1, γ.map_update_add, γ.map_update_add,
        e1, e2, e3, e4, hz1, hz2, zero_add, add_zero] at h0
      exact eq_neg_of_add_eq_zero_right h0
    rw [hz1, hz2, hflip, smul_zero, zero_add, smul_zero, add_zero]
    simp only [Complex.real_smul]
    push_cast
    ring
  rw [hval α, hval β, h]

lemma p1b_omegaFS_eq_extDeriv_eta0 {w : ℂ} (hw : ‖w‖ ≤ 1) (v : Fin 2 → ℂ) :
    p1_omegaFS (p1_phi0 w) (fun i => fderiv ℝ p1_phi0 w (v i)) =
      extDeriv p1b_eta0 (p1_phi0 w) (fun i => fderiv ℝ p1_phi0 w (v i)) := by
  rw [p1b_extDeriv_eta0_eq_etaC (p1b_phi0_re00_gt_quarter hw)]
  let α : ℂ [⋀^Fin 2]→L[ℝ] ℂ :=
    (p1_omegaFS (p1_phi0 w)).compContinuousLinearMap (fderiv ℝ p1_phi0 w)
  let β : ℂ [⋀^Fin 2]→L[ℝ] ℂ := extDeriv p1b_etaC w
  change α v = β v
  refine p1b_alt2_complex_eq_of_basis ?_ v
  change p1_omegaFS (p1_phi0 w) (fun i => fderiv ℝ p1_phi0 w (![1, Complex.I] i)) =
    extDeriv p1b_etaC w ![1, Complex.I]
  rw [p1b_omegaFS_phi0_basis, p1b_extDeriv_etaC_basis]

lemma p1b_period_omegaFS_eq_eta0 {s : Simplex 2 ℂ} (hs : IsSmoothSimplex s)
    (hs_bd : ∀ t : BarySimplex 2, ‖s t‖ ≤ 1) :
    simplexPeriod p1_omegaFS (pushSimplex p1_phi0 s) =
      period p1b_eta0 (boundary 1 (Finsupp.single (pushSimplex p1_phi0 s) 1)) := by
  have hσ_smooth : IsSmoothSimplex (pushSimplex p1_phi0 s) :=
    isSmoothSimplex_pushSimplex p1_contDiff_phi0 hs
  rw [stokes_simplex p1b_eta0 p1b_contDiff_eta0 hσ_smooth]
  obtain ⟨gC, hgC_cd, hgC_eq⟩ := hs
  let g := simplexExtension (pushSimplex p1_phi0 s)
  have hg_eq : g = Classical.choose hσ_smooth := by
    simp [g, simplexExtension, hσ_smooth]
  have hspec := Classical.choose_spec hσ_smooth
  have heqOn : EqOn g (p1_phi0 ∘ gC) (S_wp_hodge_conjecture.stdSimplex 2) := by
    intro t ht
    rw [hg_eq]
    have h1 := hspec.2 (toBary t ht)
    have h2 := hgC_eq (toBary t ht)
    simpa [toBary_succ, Function.comp_apply, pushSimplex, ← h2] using h1
  have hfdOn : EqOn (fderiv ℝ g) (fderiv ℝ (p1_phi0 ∘ gC)) (S_wp_hodge_conjecture.stdSimplex 2) :=
    fderiv_eqOn_stdSimplex
      (by rw [hg_eq]; exact (hspec.1 1).differentiable one_ne_zero)
      (((p1_contDiff_phi0 1).comp (hgC_cd 1)).differentiable one_ne_zero)
      heqOn
  unfold simplexPeriod
  refine setIntegral_congr_fun (measurableSet_stdSimplex 2) fun t ht => ?_
  have hgt : g t = p1_phi0 (gC t) := heqOn ht
  have hnorm : ‖gC t‖ ≤ 1 := by
    have h2 : gC t = s (toBary t ht) := by
      simpa [toBary_succ] using hgC_eq (toBary t ht)
    rw [h2]
    exact hs_bd (toBary t ht)
  have hdg : ∀ i : Fin 2, fderiv ℝ g t (Pi.single i (1 : ℝ)) =
      fderiv ℝ p1_phi0 (gC t) (fderiv ℝ gC t (Pi.single i (1 : ℝ))) := by
    intro i
    rw [hfdOn ht]
    have hd1 : DifferentiableAt ℝ p1_phi0 (gC t) :=
      ((p1_contDiff_phi0 1).differentiable one_ne_zero) _
    have hd2 : DifferentiableAt ℝ gC t := ((hgC_cd 1).differentiable one_ne_zero) _
    rw [fderiv_comp t hd1 hd2, ContinuousLinearMap.comp_apply]
  have hfun : (fun i : Fin 2 => fderiv ℝ g t (Pi.single i (1 : ℝ))) =
      fun i => fderiv ℝ p1_phi0 (gC t) (fderiv ℝ gC t (Pi.single i (1 : ℝ))) := funext hdg
  change p1_omegaFS (g t) (fun i => fderiv ℝ g t (Pi.single i (1 : ℝ))) =
    extDeriv p1b_eta0 (g t) (fun i => fderiv ℝ g t (Pi.single i (1 : ℝ)))
  rw [hgt, hfun]
  exact p1b_omegaFS_eq_extDeriv_eta0 hnorm _

lemma p1b_prism_norm_le_one {s : Simplex 1 ℂ} (hs : ∀ t, ‖s t‖ ≤ 1) (p : Fin 2)
    (t : BarySimplex 2) :
    ‖prismSimplex p1b_cone0 s p t‖ ≤ 1 := by
  change ‖prismTime 1 p t • s (prismSpace 1 p t)‖ ≤ 1
  have hτ := prismTime_mem_Icc p t
  rw [norm_smul, Real.norm_of_nonneg hτ.1]
  calc
    prismTime 1 p t * ‖s (prismSpace 1 p t)‖ ≤ 1 * 1 := by
      gcongr
      · exact hτ.2
      · exact hs _
    _ = 1 := one_mul 1

lemma p1b_period_omegaFS_cone_eq {s : Simplex 1 ℂ} (hs_sm : IsSmoothSimplex s)
    (hs_bd : ∀ t, ‖s t‖ ≤ 1) (hs_cyc : IsCycle (Finsupp.single s 1)) :
    period p1_omegaFS
        (pushChain p1_phi0 (prism p1b_cone0 (Finsupp.single s 1) + Finsupp.single p1b_const2 1)) =
      period p1b_eta0 (pushChain p1_phi0 (Finsupp.single s 1)) := by
  let D : Chain 2 ℂ := prism p1b_cone0 (Finsupp.single s 1) + Finsupp.single p1b_const2 1
  have hD_bd : boundary 1 D = Finsupp.single s 1 := by
    dsimp only [D]
    rw [map_add, boundary_prism_of_isCycle p1b_cone0 hs_cyc, p1b_boundary_const2]
    have h1 : homotopyAt p1b_cone0 1 = ContinuousMap.id ℂ := by
      ext w; simp [homotopyAt, p1b_cone0]
    have h0 : homotopyAt p1b_cone0 0 = ContinuousMap.const ℂ (0 : ℂ) := by
      ext w; simp [homotopyAt, p1b_cone0]
    have hp0 : pushChain (homotopyAt p1b_cone0 0) (Finsupp.single s (1 : ℚ)) =
        Finsupp.single p1b_const1 (1 : ℚ) := by
      rw [h0, pushChain_single]; congr 1
    rw [h1, pushChain_id, hp0, sub_add_cancel]
  have hD_exp : pushChain p1_phi0 D =
      Finsupp.single (pushSimplex p1_phi0 (prismSimplex p1b_cone0 s 0)) (1 : ℚ) -
      Finsupp.single (pushSimplex p1_phi0 (prismSimplex p1b_cone0 s 1)) (1 : ℚ) +
      Finsupp.single (pushSimplex p1_phi0 p1b_const2) (1 : ℚ) := by
    dsimp only [D]
    rw [map_add, prism_single, Fin.sum_univ_two]
    simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one, Finsupp.single_neg,
      map_add, map_neg, pushChain_single]
    rw [sub_eq_add_neg]
  have hterm : ∀ (u : Simplex 2 ℂ), IsSmoothSimplex u → (∀ t, ‖u t‖ ≤ 1) →
      period p1_omegaFS (Finsupp.single (pushSimplex p1_phi0 u) (1 : ℚ)) =
        period p1b_eta0 (boundary 1 (Finsupp.single (pushSimplex p1_phi0 u) (1 : ℚ))) := by
    intro u hu_sm hu_bd
    have h1 : period p1_omegaFS (Finsupp.single (pushSimplex p1_phi0 u) (1 : ℚ)) =
        simplexPeriod p1_omegaFS (pushSimplex p1_phi0 u) := by
      unfold period
      rw [Finsupp.sum_single_index (by simp)]
      simp
    rw [h1, p1b_period_omegaFS_eq_eta0 hu_sm hu_bd]
  have h0_sm : IsSmoothSimplex (prismSimplex p1b_cone0 s 0) :=
    isSmoothSimplex_prismSimplex p1b_contDiff_cone0 hs_sm 0
  have h1_sm : IsSmoothSimplex (prismSimplex p1b_cone0 s 1) :=
    isSmoothSimplex_prismSimplex p1b_contDiff_cone0 hs_sm 1
  have h0_bd : ∀ t, ‖prismSimplex p1b_cone0 s 0 t‖ ≤ 1 := p1b_prism_norm_le_one hs_bd 0
  have h1_bd : ∀ t, ‖prismSimplex p1b_cone0 s 1 t‖ ≤ 1 := p1b_prism_norm_le_one hs_bd 1
  have h2_bd : ∀ t, ‖p1b_const2 t‖ ≤ 1 := fun _ => by simp [p1b_const2]
  rw [hD_exp, period_add, period_sub,
    hterm _ h0_sm h0_bd, hterm _ h1_sm h1_bd, hterm _ p1b_isSmoothSimplex_const2 h2_bd,
    ← period_sub, ← period_add, ← map_sub, ← map_add, ← hD_exp, boundary_pushChain, hD_bd]

lemma p1b_volume_stdSimplex_one :
    volume (S_wp_hodge_conjecture.stdSimplex 1) = 1 := by
  have heq : S_wp_hodge_conjecture.stdSimplex 1 = Set.pi Set.univ (fun _ : Fin 1 => Set.Icc (0 : ℝ) 1) := by
    ext u
    simp only [S_wp_hodge_conjecture.stdSimplex, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ,
      true_implies, Set.mem_Icc, Fin.forall_fin_one, Fin.sum_univ_one]
  rw [heq, MeasureTheory.volume_pi, Measure.pi_pi]
  simp [Real.volume_Icc]

lemma p1b_eta0_loop_integral (c : ℝ) (_hc : c = 2 * Real.pi ∨ c = -(2 * Real.pi)) :
    let γ : Simplex 1 ℂ := ⟨fun t => Complex.exp ((c * t.val 1 : ℝ) * Complex.I),
      Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          (continuous_const.mul ((continuous_apply (1 : Fin 2)).comp continuous_subtype_val))).mul
            continuous_const)⟩
    period p1b_eta0 (pushChain p1_phi0 (Finsupp.single γ 1)) = ((c / 2 : ℝ) : ℂ) * Complex.I := by
  intro γ
  let gγ : Param 1 → ℂ := fun u => Complex.exp ((c * u 0 : ℝ) * Complex.I)
  have hgγ_cd : ∀ r : ℕ, ContDiff ℝ r gγ := fun r => by
    have hu : ContDiff ℝ r (fun u : Param 1 => u 0) := contDiff_apply ℝ ℝ 0
    have hreal : ContDiff ℝ r (fun u : Param 1 => c * u 0) :=
      (contDiff_const (c := c)).mul hu
    have himag : ContDiff ℝ r (fun u : Param 1 => ((c * u 0 : ℝ) : ℂ) * Complex.I) :=
      (Complex.ofRealCLM.contDiff.comp hreal).mul (contDiff_const (c := Complex.I))
    exact himag.cexp
  have hgγ_eq : ∀ t : BarySimplex 1, gγ (fun i => t.val i.succ) = γ t := fun _ => rfl
  have hper : period p1b_eta0 (pushChain p1_phi0 (Finsupp.single γ 1)) =
      simplexPeriod p1b_eta0 (pushSimplex p1_phi0 γ) := by
    rw [pushChain_single]
    unfold period
    rw [Finsupp.sum_single_index (by simp)]
    simp
  rw [hper, simplexPeriod_eq_of_extension p1b_eta0 (fun r => (p1_contDiff_phi0 r).comp (hgγ_cd r))
    (fun t => by simp [pushSimplex, hgγ_eq])]
  have hnorm : ∀ u : Param 1, ‖gγ u‖ = 1 := fun u => by
    dsimp [gγ]
    simpa [mul_assoc] using Complex.norm_exp_ofReal_mul_I (c * u 0)
  have hderiv : ∀ u : Param 1, fderiv ℝ gγ u (Pi.single 0 1) = (c : ℂ) * Complex.I * gγ u := by
    intro u
    let L : ℝ → ℂ := fun r => gγ (fun _ => r)
    have hL : HasDerivAt L ((c : ℂ) * Complex.I * gγ u) (u 0) := by
      have harg : HasDerivAt (fun r : ℝ => ((c * r : ℝ) : ℂ) * Complex.I) ((c : ℂ) * Complex.I) (u 0) := by
        have h1 : HasDerivAt (fun r : ℝ => (c * r : ℝ)) c (u 0) := by
          simpa using (hasDerivAt_id (u 0)).const_mul c
        have h2 : HasDerivAt (fun r : ℝ => ((c * r : ℝ) : ℂ)) (c : ℂ) (u 0) := h1.ofReal_comp
        simpa using h2.mul_const Complex.I
      simpa [L, gγ, mul_comm] using harg.cexp
    have hcomp : HasDerivAt (fun r : ℝ => gγ (u + r • Pi.single (0 : Fin 1) (1 : ℝ)))
        ((c : ℂ) * Complex.I * gγ u) 0 := by
      have heq : (fun r : ℝ => gγ (u + r • Pi.single (0 : Fin 1) (1 : ℝ))) =
          fun r => L (r + u 0) := by
        funext r
        dsimp [L, gγ]
        simp [add_comm]
      rw [heq]
      have hL' : HasDerivAt L ((c : ℂ) * Complex.I * gγ u) (0 + u 0) := by
        simpa [zero_add] using hL
      exact hL'.comp_add_const 0 (u 0)
    have hf1 : HasFDerivAt gγ (fderiv ℝ gγ u) (u + (0 : ℝ) • Pi.single (0 : Fin 1) (1 : ℝ)) := by
      simpa using ((hgγ_cd 1).differentiable one_ne_zero u).hasFDerivAt
    have hf2 : HasDerivAt (fun r : ℝ => u + r • Pi.single (0 : Fin 1) (1 : ℝ))
        (Pi.single (0 : Fin 1) (1 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single (0 : Fin 1) (1 : ℝ))).const_add u
    have hcomp2 := hf1.comp_hasDerivAt 0 hf2
    simpa using hcomp2.unique hcomp
  have hint : ∀ u ∈ S_wp_hodge_conjecture.stdSimplex 1,
      p1b_eta0 ((⇑p1_phi0 ∘ gγ) u)
        (fun i => fderiv ℝ (⇑p1_phi0 ∘ gγ) u (Pi.single i (1 : ℝ))) =
      ((c / 2 : ℝ) : ℂ) * Complex.I := by
    intro u _
    have hd_phi : DifferentiableAt ℝ p1_phi0 (gγ u) :=
      ((p1_contDiff_phi0 1).differentiable one_ne_zero) _
    have hd_g : DifferentiableAt ℝ gγ u := ((hgγ_cd 1).differentiable one_ne_zero) _
    have hfd : (fun i : Fin 1 => fderiv ℝ (⇑p1_phi0 ∘ gγ) u (Pi.single i (1 : ℝ))) =
        fun i => fderiv ℝ p1_phi0 (gγ u) (fderiv ℝ gγ u (Pi.single i (1 : ℝ))) := by
      funext i
      rw [fderiv_comp u hd_phi hd_g, ContinuousLinearMap.comp_apply]
    rw [hfd]
    have hw : (1 / 4 : ℝ) < (p1_phi0 (gγ u) (0, 0)).re :=
      p1b_phi0_re00_gt_quarter (le_of_eq (hnorm u))
    have hpb := congrArg (fun φ : ℂ [⋀^Fin 1]→L[ℝ] ℂ => φ (fun i => fderiv ℝ gγ u (Pi.single i (1 : ℝ))))
      (p1b_pullback_eta0_eq_etaC hw)
    change p1b_eta0 (p1_phi0 (gγ u)) (fun i => fderiv ℝ p1_phi0 (gγ u) (fderiv ℝ gγ u (Pi.single i (1 : ℝ)))) =
      p1b_etaC (gγ u) (fun i => fderiv ℝ gγ u (Pi.single i (1 : ℝ))) at hpb
    dsimp only [Function.comp_apply]
    rw [hpb, p1b_etaC_apply, hderiv u]
    have hnsq : Complex.normSq (gγ u) = 1 := by
      rw [Complex.normSq_eq_norm_sq, hnorm u, one_pow]
    have hstar : star (gγ u) * ((c : ℂ) * Complex.I * gγ u) = (c : ℂ) * Complex.I := by
      calc
        star (gγ u) * ((c : ℂ) * Complex.I * gγ u)
            = (c : ℂ) * Complex.I * (gγ u * star (gγ u)) := by ring
        _ = (c : ℂ) * Complex.I * ((Complex.normSq (gγ u) : ℝ) : ℂ) := by
              rw [Complex.star_def, Complex.mul_conj]
        _ = (c : ℂ) * Complex.I := by rw [hnsq]; simp
    rw [hstar, hnsq]
    have him : ((c : ℂ) * Complex.I).im = c := by simp
    rw [him]
    push_cast
    ring
  rw [setIntegral_congr_fun (measurableSet_stdSimplex 1) hint, setIntegral_const]
  simp [Measure.real, p1b_volume_stdSimplex_one]

/-- Period of `p1_omegaFS` on `p1_D0` is `π i`. -/
theorem p1_period_omegaFS_D0 :
    period p1_omegaFS p1_D0 = Real.pi * Complex.I := by
  unfold p1_D0 p1b_D0C
  rw [p1b_period_omegaFS_cone_eq p1b_isSmoothSimplex_loop
    (fun t => by
      change ‖Complex.exp ((2 * Real.pi * t.val 1 : ℝ) * Complex.I)‖ ≤ 1
      simpa [mul_assoc] using (Complex.norm_exp_ofReal_mul_I (2 * Real.pi * t.val 1)).le)
    p1b_isCycle_loop]
  have h := p1b_eta0_loop_integral (2 * Real.pi) (Or.inl rfl)
  have hloop : period p1b_eta0 (pushChain p1_phi0 (Finsupp.single p1b_loop 1)) =
      (((2 * Real.pi) / 2 : ℝ) : ℂ) * Complex.I := by
    convert h using 3
    ext t
    rfl
  rw [hloop]
  push_cast
  ring

noncomputable def p1b_swapCLM : HSpace 1 →L[ℝ] HSpace 1 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun P (i, j) => P (Equiv.swap 0 1 i, Equiv.swap 0 1 j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

noncomputable def p1b_swapC : C(HSpace 1, HSpace 1) :=
  ⟨p1b_swapCLM, p1b_swapCLM.continuous⟩

lemma p1b_swapCLM_phi0 (w : ℂ) : p1b_swapCLM (p1_phi0 w) = p1_phi1 w := by
  funext ⟨i, j⟩
  change projPt ![1, w] (Equiv.swap 0 1 i, Equiv.swap 0 1 j) = projPt ![w, 1] (i, j)
  have hvec : (fun k : Fin 2 => ![1, w] (Equiv.swap 0 1 k)) = ![w, 1] := by
    funext k; fin_cases k <;> simp
  have hden : (∑ l : Fin 2, ![1, w] l * star (![1, w] l)) =
      ∑ l : Fin 2, ![w, 1] l * star (![w, 1] l) := by
    rw [p1b_normSum_phi0, p1b_normSum_phi1, add_comm]
  simp only [projPt]
  rw [hden]
  have hi : ![1, w] (Equiv.swap 0 1 i) = ![w, 1] i := congrFun hvec i
  have hj : ![1, w] (Equiv.swap 0 1 j) = ![w, 1] j := congrFun hvec j
  rw [hi, hj]

lemma p1b_omegaFS_swapCLM (P : HSpace 1) (v : Fin 2 → HSpace 1) :
    p1_omegaFS (p1b_swapCLM P) (fun l => p1b_swapCLM (v l)) = p1_omegaFS P v := by
  simp only [p1b_omegaFS_apply]
  let σ : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
  change (∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2,
      P (σ i, σ j) * (v 0 (σ j, σ k) * v 1 (σ k, σ i) - v 1 (σ j, σ k) * v 0 (σ k, σ i))) =
    ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2,
      P (i, j) * (v 0 (j, k) * v 1 (k, i) - v 1 (j, k) * v 0 (k, i))
  rw [Fintype.sum_equiv σ _ _ (fun i => ?_)]
  refine Fintype.sum_equiv σ _ _ (fun j => ?_)
  exact Fintype.sum_equiv σ _ _ (fun k => rfl)

lemma p1b_period_omegaFS_pushChain_swap {c : Chain 2 (HSpace 1)} (hc : IsSmoothChain c) :
    period p1_omegaFS (pushChain p1b_swapC c) = period p1_omegaFS c := by
  have hsingle : ∀ s : Simplex 2 (HSpace 1), IsSmoothSimplex s →
      simplexPeriod p1_omegaFS (pushSimplex p1b_swapC s) =
        simplexPeriod p1_omegaFS s := by
    intro s hs
    obtain ⟨g, hg, hgs⟩ := hs
    let sg : Param 2 → HSpace 1 := fun u => p1b_swapCLM (g u)
    have hsg_cd : ∀ r : ℕ, ContDiff ℝ r sg := fun r => p1b_swapCLM.contDiff.comp (hg r)
    have hsg_eq : ∀ t : BarySimplex 2, sg (fun i => t.val i.succ) =
        pushSimplex p1b_swapC s t := fun t => by
      simp [sg, pushSimplex, p1b_swapC, hgs]
    rw [simplexPeriod_eq_of_extension p1_omegaFS hsg_cd hsg_eq,
      simplexPeriod_eq_of_extension p1_omegaFS hg hgs]
    refine setIntegral_congr_fun (measurableSet_stdSimplex 2) fun t _ => ?_
    have hfd : ∀ i : Fin 2, fderiv ℝ sg t (Pi.single i (1 : ℝ)) =
        p1b_swapCLM (fderiv ℝ g t (Pi.single i (1 : ℝ))) := by
      intro i
      have hd : DifferentiableAt ℝ g t := ((hg 1).differentiable one_ne_zero) t
      have h1 := (p1b_swapCLM.hasFDerivAt.comp t hd.hasFDerivAt).fderiv
      change fderiv ℝ (p1b_swapCLM ∘ g) t (Pi.single i (1 : ℝ)) = _
      rw [h1]
      rfl
    have hfun : (fun i : Fin 2 => fderiv ℝ sg t (Pi.single i (1 : ℝ))) =
        fun i => p1b_swapCLM (fderiv ℝ g t (Pi.single i (1 : ℝ))) := funext hfd
    rw [hfun]
    exact p1b_omegaFS_swapCLM (g t) _
  have hsum : c = ∑ s ∈ c.support, (c s) • Finsupp.single s (1 : ℚ) := by
    conv_lhs => rw [← Finsupp.sum_single c]
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp [Finsupp.smul_single]
  conv_lhs => rw [hsum, map_sum]
  conv_rhs => rw [hsum]
  have hper_sum : ∀ (S : Finset (Simplex 2 (HSpace 1)))
      (f : Simplex 2 (HSpace 1) → Chain 2 (HSpace 1)),
      period p1_omegaFS (∑ s ∈ S, f s) = ∑ s ∈ S, period p1_omegaFS (f s) := by
    intro S f
    classical
    induction S using Finset.induction_on with
    | empty => simp [period]
    | insert a S ha ih => rw [Finset.sum_insert ha, period_add, ih, Finset.sum_insert ha]
  rw [hper_sum, hper_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hne : c s ≠ 0 := Finsupp.mem_support_iff.mp hs
  rw [map_smul, period_smul, period_smul, pushChain_single]
  have hp1 : period p1_omegaFS (Finsupp.single (pushSimplex p1b_swapC s) (1 : ℚ)) =
      simplexPeriod p1_omegaFS (pushSimplex p1b_swapC s) := by
    unfold period; rw [Finsupp.sum_single_index (by simp)]; simp
  have hp2 : period p1_omegaFS (Finsupp.single s (1 : ℚ)) = simplexPeriod p1_omegaFS s := by
    unfold period; rw [Finsupp.sum_single_index (by simp)]; simp
  rw [hp1, hp2, hsingle s (hc s hne)]

/-- Period of `p1_omegaFS` on `p1_D1` is `-π i`. -/
theorem p1_period_omegaFS_D1 :
    period p1_omegaFS p1_D1 = -(Real.pi * Complex.I) := by
  have hphi : p1_phi1 = p1b_swapC.comp p1_phi0 := by
    ext w ⟨i, j⟩
    exact (congrArg (fun P : HSpace 1 => P (i, j)) (p1b_swapCLM_phi0 w)).symm
  have hD1 : p1_D1 = pushChain p1b_swapC (pushChain p1_phi0 p1b_D1C) := by
    unfold p1_D1
    rw [hphi, pushChain_comp]
  have hsm : IsSmoothChain (pushChain p1_phi0 p1b_D1C) := by
    refine isSmoothChain_pushChain p1_contDiff_phi0 ?_
    refine isSmoothChain_add ?_ (isSmoothChain_single p1b_isSmoothSimplex_const2 1)
    exact isSmoothChain_prism p1b_contDiff_cone0 (isSmoothChain_single p1b_isSmoothSimplex_loopInv 1)
  rw [hD1, p1b_period_omegaFS_pushChain_swap hsm]
  unfold p1b_D1C
  rw [p1b_period_omegaFS_cone_eq p1b_isSmoothSimplex_loopInv
    (fun t => by
      change ‖Complex.exp (((-(2 * Real.pi * t.val 1) : ℝ) : ℂ) * Complex.I)‖ ≤ 1
      exact (Complex.norm_exp_ofReal_mul_I _).le)
    p1b_isCycle_loopInv]
  have h := p1b_eta0_loop_integral (-(2 * Real.pi)) (Or.inr rfl)
  have h' : period p1b_eta0 (pushChain p1_phi0 (Finsupp.single p1b_loopInv 1)) =
      (((-(2 * Real.pi)) / 2 : ℝ) : ℂ) * Complex.I := by
    convert h using 3
    ext t
    simp [p1b_loopInv, neg_mul]
  rw [h']
  push_cast
  ring

lemma p1_period_omegaFS_Sfund_eq :
    period p1_omegaFS p1_Sfund = 2 * Real.pi * Complex.I := by
  unfold p1_Sfund
  rw [period_sub, p1_period_omegaFS_D0, p1_period_omegaFS_D1]
  ring

/-- The Fubini-Study period of the fundamental 2-cycle `[CP^1]` is nonzero. -/
theorem p1_period_omegaFS_Sfund :
    period p1_omegaFS p1_Sfund ≠ 0 := by
  rw [p1_period_omegaFS_Sfund_eq]
  exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

end P1ChartsFS


/-! ## Degree-2 de Rham injectivity on `CP^1` (Claude; glue for Agy's P1 sections)

Every smooth 2-cycle on `CP1` is smoothly homologous in `CP1` to `q • p1_Sfund`
(`p1_deg2_homologous_Sfund`), so a smooth 2-cycle with zero Fubini-Study period bounds a smooth
3-chain in `CP1` (`dri_deg2_P1`). Route: two-set excision on the ambient open sets
`{P (0,0) ≠ 0}`, `{P (1,1) ≠ 0}`, winding in the overlap, contraction in each chart. -/

section P1Deg2Glue

lemma p1g_chainIn_smul {k : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E} (q : ℚ)
    {a : Chain k E} (ha : ChainIn X a) : ChainIn X (q • a) := by
  intro s hs t
  refine ha s (fun h => hs ?_) t
  rw [Finsupp.smul_apply, h, smul_zero]

lemma p1g_chainIn_add {k : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E}
    {a b : Chain k E} (ha : ChainIn X a) (hb : ChainIn X b) : ChainIn X (a + b) := by
  intro s hs t
  by_cases h : a s = 0
  · refine hb s (fun h' => hs ?_) t
    rw [Finsupp.add_apply, h, h', add_zero]
  · exact ha s h t

lemma p1g_chainIn_neg {k : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E}
    {a : Chain k E} (ha : ChainIn X a) : ChainIn X (-a) := by
  intro s hs t
  refine ha s (fun h => hs ?_) t
  rw [Finsupp.neg_apply, h, neg_zero]

lemma p1g_chainIn_mono {k : ℕ} {E : Type*} [TopologicalSpace E] {X Y : Set E} (hXY : X ⊆ Y)
    {a : Chain k E} (ha : ChainIn X a) : ChainIn Y a :=
  fun s hs t => hXY (ha s hs t)

lemma p1g_chainIn_inter {k : ℕ} {E : Type*} [TopologicalSpace E] {X Y : Set E}
    {a : Chain k E} (hX : ChainIn X a) (hY : ChainIn Y a) : ChainIn (X ∩ Y) a :=
  fun s hs t => ⟨hX s hs t, hY s hs t⟩

/-- If every simplex of `d = cU + cV` satisfies `P`, the split survives filtering by `P`. -/
lemma p1g_filter_split {k : ℕ} {E : Type*} [TopologicalSpace E] (P : Simplex k E → Prop) [DecidablePred P]
    {d cU cV : Chain k E} (hd : ∀ s, d s ≠ 0 → P s) (h : d = cU + cV) :
    d = cU.filter P + cV.filter P := by
  ext s
  rw [Finsupp.add_apply, Finsupp.filter_apply, Finsupp.filter_apply]
  by_cases hs : P s
  · rw [if_pos hs, if_pos hs, h, Finsupp.add_apply]
  · rw [if_neg hs, if_neg hs, add_zero]
    by_contra hne
    exact hs (hd s hne)

lemma p1g_filter_ne {k : ℕ} {E : Type*} [TopologicalSpace E] (P : Simplex k E → Prop) [DecidablePred P]
    {c : Chain k E} {s : Simplex k E} (hs : c.filter P s ≠ 0) : P s ∧ c s ≠ 0 := by
  rw [Finsupp.filter_apply] at hs
  by_cases h : P s
  · rw [if_pos h] at hs
    exact ⟨h, hs⟩
  · exact (hs (if_neg h)).elim

lemma p1g_CP1_subset : CP1 ⊆ {P : HSpace 1 | P (0, 0) ≠ 0} ∪ {P : HSpace 1 | P (1, 1) ≠ 0} := by
  intro P hP
  by_cases h0 : P (0, 0) = 0
  · right
    intro h1
    have h := (p1_diag_sum_one P hP).1
    rw [h0, h1] at h
    norm_num at h
  · exact Or.inl h0

lemma p1g_phi0_mem_inter {w : ℂ} (hw : w ≠ 0) : p1_phi0 w ∈ p1_U0 ∩ p1_U1 := by
  refine ⟨p1_phi0_mem_U0 w, ?_⟩
  rw [← p1_phi1_inv_eq_phi0 w hw]
  exact p1_phi1_mem_U1 w⁻¹

lemma p1g_U0_subset : p1_U0 ⊆ CP1 := fun _ h => h.1

lemma p1g_U1_subset : p1_U1 ⊆ CP1 := fun _ h => h.1

lemma p1g_loop_eq : p1_loop = p1b_loop := ContinuousMap.ext fun _ => rfl

/-- Excision step: a smooth 2-cycle on `CP1` is smoothly homologous in `CP1` to a smooth chain in
`p1_U0` plus a smooth chain in `p1_U1`. -/
theorem p1g_split {c : Chain 2 (HSpace 1)} (hcX : ChainIn CP1 c) (hcS : IsSmoothChain c)
    (hcC : boundary 1 c = 0) :
    ∃ cU cV : Chain 2 (HSpace 1), ChainIn p1_U0 cU ∧ IsSmoothChain cU ∧
      ChainIn p1_U1 cV ∧ IsSmoothChain cV ∧
      ∃ b : Chain 3 (HSpace 1), ChainIn CP1 b ∧ IsSmoothChain b ∧ boundary 2 b = cU + cV - c := by
  classical
  have hO0 : IsOpen {P : HSpace 1 | P (0, 0) ≠ 0} := isOpen_ne_fun (continuous_apply _) continuous_const
  have hO1 : IsOpen {P : HSpace 1 | P (1, 1) ≠ 0} := isOpen_ne_fun (continuous_apply _) continuous_const
  obtain ⟨N, cU, cV, hU, hV, hsplit⟩ :=
    chain_split_of_open_cover hO0 hO1 c (p1g_chainIn_mono p1g_CP1_subset hcX)
  let P : Simplex 2 (HSpace 1) → Prop := fun s => (∀ t, s t ∈ CP1) ∧ IsSmoothSimplex s
  have hd : ∀ s, ((sdChain 2 (HSpace 1))^[N] c) s ≠ 0 → P s := fun s hs =>
    ⟨chainIn_sdChain_iterate (N := N) hcX s hs, isSmoothChain_sdChain_iterate (N := N) hcS s hs⟩
  have hsplit' := p1g_filter_split P hd hsplit
  refine ⟨cU.filter P, cV.filter P, ?_, ?_, ?_, ?_,
    sdHomIter 2 (HSpace 1) N c, chainIn_sdHomIter hcX, isSmoothChain_sdHomIter hcS, ?_⟩
  · intro s hs t
    obtain ⟨hP, hs'⟩ := p1g_filter_ne P hs
    exact ⟨hP.1 t, hU s hs' t⟩
  · intro s hs
    exact (p1g_filter_ne P hs).1.2
  · intro s hs t
    obtain ⟨hP, hs'⟩ := p1g_filter_ne P hs
    exact ⟨hP.1 t, hV s hs' t⟩
  · intro s hs
    exact (p1g_filter_ne P hs).1.2
  · have h := boundary_sdHomIter N c
    rw [hcC, map_zero, add_zero] at h
    rw [h, ← hsplit']

/-- `H_2(CP^1)` is generated by the fundamental cycle, in the smooth chains of `CP1`. -/
theorem p1_deg2_homologous_Sfund {c : Chain 2 (HSpace 1)} (hcX : ChainIn CP1 c)
    (hcS : IsSmoothChain c) (hcC : boundary 1 c = 0) :
    ∃ q : ℚ, ∃ B : Chain 3 (HSpace 1), ChainIn CP1 B ∧ IsSmoothChain B ∧
      boundary 2 B = c - q • p1_Sfund := by
  obtain ⟨cU, cV, hU, hUs, hV, hVs, b, hbX, hbS, hdb⟩ := p1g_split hcX hcS hcC
  have hsum : boundary 1 cU + boundary 1 cV = 0 := by
    have h := congrArg (boundary 1) hdb
    rw [cs_boundary_comp_boundary, map_sub, map_add, hcC, sub_zero] at h
    exact h.symm
  set z := boundary 1 cU with hz
  have hzneg : z = -boundary 1 cV := eq_neg_of_add_eq_zero_left hsum
  have hzU0 : ChainIn p1_U0 z := cs_chainIn_boundary hU
  have hzU1 : ChainIn p1_U1 z := by
    rw [hzneg]
    exact p1g_chainIn_neg (cs_chainIn_boundary hV)
  have hzS : IsSmoothChain z := isSmoothChain_boundary hUs
  have hzC : boundary 0 z = 0 := cs_boundary_comp_boundary cU
  obtain ⟨z', hz'S, hpush, hC⟩ := p1_pullback_U0 hzU0 hzS
  have hz'X := hC (p1g_chainIn_inter hzU0 hzU1)
  have hz'C : boundary 0 z' = 0 := by
    apply p1b_pushChain_injective (k := 0) p1b_phi0_injective
    rw [map_zero, ← boundary_pushChain, hpush, hzC]
  obtain ⟨q, a, haX, haS, ha⟩ := p1_cstar_cycle1_homologous_loop hz'X hz'S hz'C
  set L := pushChain p1_phi0 (Finsupp.single p1b_loop (1 : ℚ)) with hL
  set A := pushChain p1_phi0 a with hA
  have hAX : ChainIn (p1_U0 ∩ p1_U1) A :=
    chainIn_pushChain p1_phi0 (fun w hw => p1g_phi0_mem_inter hw) haX
  have hAS : IsSmoothChain A := isSmoothChain_pushChain p1_contDiff_phi0 haS
  have hdA : boundary 1 A = z - q • L := by
    rw [hA, boundary_pushChain, ha, map_sub, map_smul, hpush, p1g_loop_eq]
  have hD0 := p1_boundary_D0
  have hD1 := p1_boundary_D1
  -- the two single-chart cycles
  have hX0C : boundary 1 (cU - q • p1_D0 - A) = 0 := by
    rw [map_sub, map_sub, map_smul, hD0, hdA, ← hz, ← hL]
    abel
  have hX1C : boundary 1 (cV + q • p1_D1 + A) = 0 := by
    rw [map_add, map_add, map_smul, hD1, hdA, hzneg, ← hL]
    abel
  have hX0X : ChainIn p1_U0 (cU - q • p1_D0 - A) :=
    cs_chainIn_sub (cs_chainIn_sub hU (p1g_chainIn_smul q p1_chainIn_D0))
      (p1g_chainIn_mono Set.inter_subset_left hAX)
  have hX1X : ChainIn p1_U1 (cV + q • p1_D1 + A) :=
    p1g_chainIn_add (p1g_chainIn_add hV (p1g_chainIn_smul q p1_chainIn_D1))
      (p1g_chainIn_mono Set.inter_subset_right hAX)
  have hX0S : IsSmoothChain (cU - q • p1_D0 - A) :=
    isSmoothChain_sub (isSmoothChain_sub hUs (isSmoothChain_smul q p1_isSmoothChain_D0)) hAS
  have hX1S : IsSmoothChain (cV + q • p1_D1 + A) :=
    isSmoothChain_add (isSmoothChain_add hVs (isSmoothChain_smul q p1_isSmoothChain_D1)) hAS
  obtain ⟨B0, hB0X, hB0S, hB0⟩ := p1_contract_U0_deg2 hX0X hX0S hX0C
  obtain ⟨B1, hB1X, hB1S, hB1⟩ := p1_contract_U1_deg2 hX1X hX1S hX1C
  refine ⟨q, B0 + B1 - b,
    cs_chainIn_sub (p1g_chainIn_add (p1g_chainIn_mono p1g_U0_subset hB0X)
      (p1g_chainIn_mono p1g_U1_subset hB1X)) hbX,
    isSmoothChain_sub (isSmoothChain_add hB0S hB1S) hbS, ?_⟩
  rw [map_sub, map_add, hB0, hB1, hdb, p1_Sfund, smul_sub]
  abel

/-- Degree-2 de Rham injectivity on `CP^1`: a smooth 2-cycle on `CP1` whose Fubini-Study period
vanishes bounds a smooth 3-chain in `CP1`. -/
theorem dri_deg2_P1 {c : Chain 2 (HSpace 1)} (hcX : ChainIn CP1 c) (hcS : IsSmoothChain c)
    (hcC : boundary 1 c = 0) (hper : period p1_omegaFS c = 0) :
    ∃ b : Chain 3 (HSpace 1), ChainIn CP1 b ∧ IsSmoothChain b ∧ boundary 2 b = c := by
  obtain ⟨q, B, hBX, hBS, hB⟩ := p1_deg2_homologous_Sfund hcX hcS hcC
  have h0 := p1_period_boundary2_eq_zero p1_contDiff_omegaFS hBX hBS
  rw [hB, period_sub, period_smul, hper, zero_sub, neg_eq_zero] at h0
  have hq : q = 0 := by
    rcases mul_eq_zero.1 h0 with h | h
    · exact_mod_cast h
    · exact (p1_period_omegaFS_Sfund h).elim
  refine ⟨B, hBX, hBS, ?_⟩
  rw [hB, hq, zero_smul, sub_zero]

/-- The same, with the hypothesis of the statement-style de Rham test (all smooth 2-forms). -/
theorem dri_deg2_P1_of_periods {c : Chain 2 (HSpace 1)} (hcX : ChainIn CP1 c)
    (hcS : IsSmoothChain c) (hcC : boundary 1 c = 0)
    (hper : ∀ ω : AmbientForm (HSpace 1) 2, (∀ r : ℕ, ContDiff ℝ r ω) → period ω c = 0) :
    ∃ b : Chain 3 (HSpace 1), ChainIn CP1 b ∧ IsSmoothChain b ∧ boundary 2 b = c :=
  dri_deg2_P1 hcX hcS hcC (hper p1_omegaFS p1_contDiff_omegaFS)

end P1Deg2Glue


/-! ## Degree-2 de Rham injectivity on `CP^n` (Claude)

`dri_deg2_Pn`: a smooth 2-cycle on `Pn n` (`n ≥ 1`) with zero period against the Fubini-Study
form `pnFS n` bounds a smooth 3-chain in `Pn n`. Route: generic projection from a codimension-2
centre missing the cycle (via `OMA.HodgeChainAvoidance.ae_avoids_carrier`, @Baseball6438), a
straight-line homotopy onto a line, Stokes for `pnFS` on `Pn n` (tangent vectors of idempotents are
off-diagonal), and `dri_deg2_P1` on the line. The Fubini-Study form below generalises Agy's
`p1_omegaFS` verbatim from `Fin 2` to `Fin (n + 1)`. -/

section PnDeg2

/-- Complex projective space `CP^n` inside `HSpace n`. -/
def Pn (n : ℕ) : Set (HSpace n) :=
  {P | ∃ z : Fin (n + 1) → ℂ, z ≠ 0 ∧ projPt z = P}

lemma pn_one_eq_CP1 : Pn 1 = CP1 := rfl

noncomputable def pnFS_alt {n : ℕ} (P : HSpace n) : (HSpace n) [⋀^Fin 2]→ₗ[ℝ] ℂ :=
  AlternatingMap.mk
    { toFun := fun v =>
        ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ∑ k : Fin (n + 1),
          P (i, j) * (v 0 (j, k) * v 1 (k, i) - v 1 (j, k) * v 0 (k, i))
      map_update_add' := fun v l x y => by
        fin_cases l
        · simp_rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          change P (i, j) * (Function.update v (0 : Fin 2) (x + y) 0 (j, k) *
              Function.update v (0 : Fin 2) (x + y) 1 (k, i) -
            Function.update v (0 : Fin 2) (x + y) 1 (j, k) *
              Function.update v (0 : Fin 2) (x + y) 0 (k, i)) =
            P (i, j) * (Function.update v (0 : Fin 2) x 0 (j, k) *
              Function.update v (0 : Fin 2) x 1 (k, i) -
            Function.update v (0 : Fin 2) x 1 (j, k) *
              Function.update v (0 : Fin 2) x 0 (k, i)) +
            P (i, j) * (Function.update v (0 : Fin 2) y 0 (j, k) *
              Function.update v (0 : Fin 2) y 1 (k, i) -
            Function.update v (0 : Fin 2) y 1 (j, k) *
              Function.update v (0 : Fin 2) y 0 (k, i))
          rw [Function.update_self, Function.update_self, Function.update_self,
            Function.update_of_ne (Fin.ne_of_val_ne Nat.one_ne_zero),
            Function.update_of_ne (Fin.ne_of_val_ne Nat.one_ne_zero),
            Function.update_of_ne (Fin.ne_of_val_ne Nat.one_ne_zero)]
          simp only [Pi.add_apply]
          ring
        · simp_rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          change P (i, j) * (Function.update v (1 : Fin 2) (x + y) 0 (j, k) *
              Function.update v (1 : Fin 2) (x + y) 1 (k, i) -
            Function.update v (1 : Fin 2) (x + y) 1 (j, k) *
              Function.update v (1 : Fin 2) (x + y) 0 (k, i)) =
            P (i, j) * (Function.update v (1 : Fin 2) x 0 (j, k) *
              Function.update v (1 : Fin 2) x 1 (k, i) -
            Function.update v (1 : Fin 2) x 1 (j, k) *
              Function.update v (1 : Fin 2) x 0 (k, i)) +
            P (i, j) * (Function.update v (1 : Fin 2) y 0 (j, k) *
              Function.update v (1 : Fin 2) y 1 (k, i) -
            Function.update v (1 : Fin 2) y 1 (j, k) *
              Function.update v (1 : Fin 2) y 0 (k, i))
          rw [Function.update_self, Function.update_self, Function.update_self,
            Function.update_of_ne (Fin.ne_of_val_ne Nat.zero_ne_one),
            Function.update_of_ne (Fin.ne_of_val_ne Nat.zero_ne_one),
            Function.update_of_ne (Fin.ne_of_val_ne Nat.zero_ne_one)]
          simp only [Pi.add_apply]
          ring
      map_update_smul' := fun v l r x => by
        fin_cases l
        · simp_rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          change P (i, j) * (Function.update v (0 : Fin 2) (r • x) 0 (j, k) *
              Function.update v (0 : Fin 2) (r • x) 1 (k, i) -
            Function.update v (0 : Fin 2) (r • x) 1 (j, k) *
              Function.update v (0 : Fin 2) (r • x) 0 (k, i)) =
            r • (P (i, j) * (Function.update v (0 : Fin 2) x 0 (j, k) *
              Function.update v (0 : Fin 2) x 1 (k, i) -
            Function.update v (0 : Fin 2) x 1 (j, k) *
              Function.update v (0 : Fin 2) x 0 (k, i)))
          rw [Function.update_self, Function.update_self,
            Function.update_of_ne (Fin.ne_of_val_ne Nat.one_ne_zero),
            Function.update_of_ne (Fin.ne_of_val_ne Nat.one_ne_zero)]
          simp only [Pi.smul_apply, Complex.real_smul]
          ring
        · simp_rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          change P (i, j) * (Function.update v (1 : Fin 2) (r • x) 0 (j, k) *
              Function.update v (1 : Fin 2) (r • x) 1 (k, i) -
            Function.update v (1 : Fin 2) (r • x) 1 (j, k) *
              Function.update v (1 : Fin 2) (r • x) 0 (k, i)) =
            r • (P (i, j) * (Function.update v (1 : Fin 2) x 0 (j, k) *
              Function.update v (1 : Fin 2) x 1 (k, i) -
            Function.update v (1 : Fin 2) x 1 (j, k) *
              Function.update v (1 : Fin 2) x 0 (k, i)))
          rw [Function.update_self, Function.update_self,
            Function.update_of_ne (Fin.ne_of_val_ne Nat.zero_ne_one),
            Function.update_of_ne (Fin.ne_of_val_ne Nat.zero_ne_one)]
          simp only [Pi.smul_apply, Complex.real_smul]
          ring }
    (fun v i j hij hne => by
      have hv01 : v 0 = v 1 := by
        fin_cases i <;> fin_cases j
        · exact absurd rfl hne
        · exact hij
        · exact hij.symm
        · exact absurd rfl hne
      simp [hv01])

noncomputable def pnFS_calt {n : ℕ} (P : HSpace n) : (HSpace n) [⋀^Fin 2]→L[ℝ] ℂ :=
  (pnFS_alt P).mkContinuous (2 * ((n : ℝ) + 1) ^ 3 * ‖P‖) fun v => by
    change ‖∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ∑ k : Fin (n + 1),
      P (i, j) * (v 0 (j, k) * v 1 (k, i) - v 1 (j, k) * v 0 (k, i))‖ ≤
      2 * ((n : ℝ) + 1) ^ 3 * ‖P‖ * ∏ l : Fin 2, ‖v l‖
    rw [Fin.prod_univ_two]
    have hterm : ∀ i j k : Fin (n + 1),
        ‖P (i, j) * (v 0 (j, k) * v 1 (k, i) - v 1 (j, k) * v 0 (k, i))‖ ≤
          2 * ‖P‖ * (‖v 0‖ * ‖v 1‖) := by
      intro i j k
      have hP : ‖P (i, j)‖ ≤ ‖P‖ := norm_le_pi_norm P (i, j)
      have hv01 : ‖v 0 (j, k)‖ ≤ ‖v 0‖ := norm_le_pi_norm (v 0) (j, k)
      have hv12 : ‖v 1 (k, i)‖ ≤ ‖v 1‖ := norm_le_pi_norm (v 1) (k, i)
      have hv11 : ‖v 1 (j, k)‖ ≤ ‖v 1‖ := norm_le_pi_norm (v 1) (j, k)
      have hv02 : ‖v 0 (k, i)‖ ≤ ‖v 0‖ := norm_le_pi_norm (v 0) (k, i)
      have hsub : ‖v 0 (j, k) * v 1 (k, i) - v 1 (j, k) * v 0 (k, i)‖ ≤ 2 * (‖v 0‖ * ‖v 1‖) := by
        calc
          ‖v 0 (j, k) * v 1 (k, i) - v 1 (j, k) * v 0 (k, i)‖
              ≤ ‖v 0 (j, k) * v 1 (k, i)‖ + ‖v 1 (j, k) * v 0 (k, i)‖ := norm_sub_le _ _
          _ = ‖v 0 (j, k)‖ * ‖v 1 (k, i)‖ + ‖v 1 (j, k)‖ * ‖v 0 (k, i)‖ := by
                rw [norm_mul, norm_mul]
          _ ≤ ‖v 0‖ * ‖v 1‖ + ‖v 1‖ * ‖v 0‖ := by gcongr
          _ = 2 * (‖v 0‖ * ‖v 1‖) := by ring
      calc
        ‖P (i, j) * (v 0 (j, k) * v 1 (k, i) - v 1 (j, k) * v 0 (k, i))‖
            = ‖P (i, j)‖ * ‖v 0 (j, k) * v 1 (k, i) - v 1 (j, k) * v 0 (k, i)‖ := norm_mul _ _
        _ ≤ ‖P‖ * (2 * (‖v 0‖ * ‖v 1‖)) := by gcongr
        _ = 2 * ‖P‖ * (‖v 0‖ * ‖v 1‖) := by ring
    calc
      ‖∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ∑ k : Fin (n + 1),
          P (i, j) * (v 0 (j, k) * v 1 (k, i) - v 1 (j, k) * v 0 (k, i))‖
          ≤ ∑ i : Fin (n + 1), ‖∑ j : Fin (n + 1), ∑ k : Fin (n + 1),
              P (i, j) * (v 0 (j, k) * v 1 (k, i) - v 1 (j, k) * v 0 (k, i))‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ‖∑ k : Fin (n + 1),
              P (i, j) * (v 0 (j, k) * v 1 (k, i) - v 1 (j, k) * v 0 (k, i))‖ := by
            refine Finset.sum_le_sum fun i _ => norm_sum_le _ _
      _ ≤ ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ∑ k : Fin (n + 1),
              ‖P (i, j) * (v 0 (j, k) * v 1 (k, i) - v 1 (j, k) * v 0 (k, i))‖ := by
            refine Finset.sum_le_sum fun i _ =>
              Finset.sum_le_sum fun j _ => norm_sum_le _ _
      _ ≤ ∑ _i : Fin (n + 1), ∑ _j : Fin (n + 1), ∑ _k : Fin (n + 1), (2 * ‖P‖ * (‖v 0‖ * ‖v 1‖)) := by
            refine Finset.sum_le_sum fun i _ =>
              Finset.sum_le_sum fun j _ =>
                Finset.sum_le_sum fun k _ => hterm i j k
      _ = 2 * ((n : ℝ) + 1) ^ 3 * ‖P‖ * (‖v 0‖ * ‖v 1‖) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast
            ring

noncomputable def pnFS_clm (n : ℕ) : HSpace n →L[ℝ] ((HSpace n) [⋀^Fin 2]→L[ℝ] ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun P => pnFS_calt P
      map_add' := fun P₁ P₂ => by
        ext v
        change (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ∑ k : Fin (n + 1),
            (P₁ (i, j) + P₂ (i, j)) * (v 0 (j, k) * v 1 (k, i) - v 1 (j, k) * v 0 (k, i))) =
          (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ∑ k : Fin (n + 1),
            P₁ (i, j) * (v 0 (j, k) * v 1 (k, i) - v 1 (j, k) * v 0 (k, i))) +
          (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ∑ k : Fin (n + 1),
            P₂ (i, j) * (v 0 (j, k) * v 1 (k, i) - v 1 (j, k) * v 0 (k, i)))
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        ring
      map_smul' := fun r P => by
        ext v
        change (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ∑ k : Fin (n + 1),
            ((r : ℂ) * P (i, j)) * (v 0 (j, k) * v 1 (k, i) - v 1 (j, k) * v 0 (k, i))) =
          (r : ℂ) * ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ∑ k : Fin (n + 1),
            P (i, j) * (v 0 (j, k) * v 1 (k, i) - v 1 (j, k) * v 0 (k, i))
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        ring }

/-- Fubini-Study 2-form on `HSpace n`: `ω(P)(v0, v1) = tr (P (v0 v1 - v1 v0))`. -/
noncomputable def pnFS (n : ℕ) : AmbientForm (HSpace n) 2 :=
  fun P => pnFS_clm n P

lemma pnFS_apply {n : ℕ} (P : HSpace n) (v : Fin 2 → HSpace n) :
    pnFS n P v =
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ∑ k : Fin (n + 1),
        P (i, j) * (v 0 (j, k) * v 1 (k, i) - v 1 (j, k) * v 0 (k, i)) := rfl

lemma pn_contDiff_FS (n : ℕ) : ∀ r : ℕ, ContDiff ℝ r (pnFS n) :=
  fun _ => (pnFS_clm n).contDiff

lemma pnFS_one_apply (P : HSpace 1) (v : Fin 2 → HSpace 1) : pnFS 1 P v = p1_omegaFS P v := rfl

/-! ### Stokes for the Fubini-Study form on `Pn n` -/

/-- A point of `HSpace n` read as a square matrix. -/
def pnM {n : ℕ} (P : HSpace n) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.of fun i j => P (i, j)

lemma pnFS_eq_trace {n : ℕ} (A : HSpace n) (v : Fin 2 → HSpace n) :
    pnFS n A v = (pnM A * (pnM (v 0) * pnM (v 1) - pnM (v 1) * pnM (v 0))).trace := by
  rw [pnFS_apply]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.sub_apply, pnM, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]

/-- Off-diagonal blocks with respect to an idempotent. -/
lemma pn_offdiag_facts {m : ℕ} {P x : Matrix (Fin m) (Fin m) ℂ} (hP : P * P = P)
    (hx : x * P + P * x = x) :
    P * x * P = 0 ∧ (1 - P) * x * (1 - P) = 0 ∧ (1 - P) * x = x * P ∧ P * x = x * (1 - P) := by
  have h1 : (1 - P) * x = x * P := by
    rw [sub_mul, one_mul]
    nth_rewrite 1 [← hx]
    abel
  have h2 : P * x = x * (1 - P) := by
    rw [mul_sub, mul_one]
    nth_rewrite 2 [← hx]
    abel
  refine ⟨?_, ?_, h1, h2⟩
  · rw [h2, mul_assoc, sub_mul, one_mul, hP, sub_self, mul_zero]
  · rw [h1, mul_assoc, mul_sub, mul_one, hP, sub_self, mul_zero]

/-- The trace of a product of three off-diagonal blocks vanishes. -/
lemma pn_trace_offdiag {m : ℕ} {P a b c : Matrix (Fin m) (Fin m) ℂ} (hP : P * P = P)
    (ha : a * P + P * a = a) (hb : b * P + P * b = b) (hc : c * P + P * c = c) :
    (a * b * c).trace = 0 := by
  obtain ⟨-, -, ha1, ha2⟩ := pn_offdiag_facts hP ha
  obtain ⟨-, -, hb1, hb2⟩ := pn_offdiag_facts hP hb
  obtain ⟨hc0, hc3, -, -⟩ := pn_offdiag_facts hP hc
  have hQ : (1 - P) * (1 - P) = 1 - P := by
    rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, hP]
    abel
  have e1 : P * (a * b * c) * P = 0 := by
    calc P * (a * b * c) * P = (P * a) * b * c * P := by simp only [mul_assoc]
      _ = a * ((1 - P) * b) * c * P := by rw [ha2]; simp only [mul_assoc]
      _ = a * b * (P * c * P) := by rw [hb1]; simp only [mul_assoc]
      _ = 0 := by rw [hc0, mul_zero]
  have e2 : (1 - P) * (a * b * c) * (1 - P) = 0 := by
    calc (1 - P) * (a * b * c) * (1 - P) = ((1 - P) * a) * b * c * (1 - P) := by
          simp only [mul_assoc]
      _ = a * (P * b) * c * (1 - P) := by rw [ha1]; simp only [mul_assoc]
      _ = a * b * ((1 - P) * c * (1 - P)) := by rw [hb2]; simp only [mul_assoc]
      _ = 0 := by rw [hc3, mul_zero]
  have hsplit : (a * b * c).trace = (P * (a * b * c)).trace + ((1 - P) * (a * b * c)).trace := by
    rw [← Matrix.trace_add, ← add_mul, add_sub_cancel, one_mul]
  have t1 : (P * (a * b * c)).trace = 0 := by
    calc (P * (a * b * c)).trace = (P * (P * (a * b * c))).trace := by
          conv_rhs => rw [← mul_assoc, hP]
      _ = (P * (a * b * c) * P).trace := by rw [Matrix.trace_mul_comm]
      _ = 0 := by rw [e1, Matrix.trace_zero]
  have t2 : ((1 - P) * (a * b * c)).trace = 0 := by
    calc ((1 - P) * (a * b * c)).trace = ((1 - P) * ((1 - P) * (a * b * c))).trace := by
          conv_rhs => rw [← mul_assoc, hQ]
      _ = ((1 - P) * (a * b * c) * (1 - P)).trace := by rw [Matrix.trace_mul_comm]
      _ = 0 := by rw [e2, Matrix.trace_zero]
  rw [hsplit, t1, t2, add_zero]

/-- Points of `Pn n` are idempotent matrices. -/
lemma pn_idem {n : ℕ} {P : HSpace n} (hP : P ∈ Pn n) : pnM P * pnM P = pnM P := by
  obtain ⟨z, hz, rfl⟩ := hP
  have hN := normSum_ne_zero hz
  ext i j
  simp only [Matrix.mul_apply, pnM, Matrix.of_apply, projPt]
  calc ∑ k, z i * star (z k) / (∑ l, z l * star (z l)) * (z k * star (z j) / (∑ l, z l * star (z l)))
      = z i * star (z j) / (∑ l, z l * star (z l)) ^ 2 * ∑ k, z k * star (z k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        field_simp
    _ = z i * star (z j) / (∑ l, z l * star (z l)) := by
        field_simp

lemma pn_idem_apply {n : ℕ} {P : HSpace n} (hP : P ∈ Pn n) (i j : Fin (n + 1)) :
    ∑ k, P (i, k) * P (k, j) = P (i, j) := by
  have h := congrFun (congrFun (pn_idem hP) i) j
  simpa only [Matrix.mul_apply, pnM, Matrix.of_apply] using h

/-- Tangent vectors to `Pn n` are off-diagonal with respect to the point. -/
lemma pn_tangent_offdiag {n m : ℕ} {g : Param m → HSpace n} {t : Param m}
    (hg : DifferentiableAt ℝ g t) (hX : ∀ᶠ x in nhds t, g x ∈ Pn n) (e : Param m) :
    pnM (fderiv ℝ g t e) * pnM (g t) + pnM (g t) * pnM (fderiv ℝ g t e) =
      pnM (fderiv ℝ g t e) := by
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_apply, pnM, Matrix.of_apply]
  set G := fderiv ℝ g t with hG
  let pr : Fin (n + 1) × Fin (n + 1) → (HSpace n →L[ℝ] ℂ) := fun a =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) × Fin (n + 1) => ℂ) a
  have hcoord : ∀ a : Fin (n + 1) × Fin (n + 1),
      HasFDerivAt (fun x => g x a) ((pr a).comp G) t :=
    fun a => (pr a).hasFDerivAt.comp t hg.hasFDerivAt
  have hφ : HasFDerivAt (fun x => (∑ k, g x (i, k) * g x (k, j)) - g x (i, j))
      ((∑ k, (g t (i, k) • (pr (k, j)).comp G + g t (k, j) • (pr (i, k)).comp G)) -
        (pr (i, j)).comp G) t :=
    (HasFDerivAt.fun_sum fun k _ => (hcoord (i, k)).mul (hcoord (k, j))).sub (hcoord (i, j))
  have hφ0 : (fun x => (∑ k, g x (i, k) * g x (k, j)) - g x (i, j)) =ᶠ[nhds t] fun _ => (0 : ℂ) := by
    filter_upwards [hX] with x hx
    rw [pn_idem_apply hx, sub_self]
  have h0 := (hasFDerivAt_const (𝕜 := ℝ) (0 : ℂ) t).congr_of_eventuallyEq hφ0
  have he := congrArg (fun L : Param m →L[ℝ] ℂ => L e) (hφ.unique h0)
  simp only [sub_apply, FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, pr] at he
  rw [← Finset.sum_add_distrib, ← sub_eq_zero.1 he]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- The exterior derivative of the Fubini-Study form vanishes on off-diagonal tangent vectors. -/
lemma pn_extDeriv_FS_eq_zero {n : ℕ} {P : HSpace n} (hP : pnM P * pnM P = pnM P)
    (v : Fin 3 → HSpace n) (hv : ∀ i, pnM (v i) * pnM P + pnM P * pnM (v i) = pnM (v i)) :
    extDeriv (pnFS n) P v = 0 := by
  have hdiff : DifferentiableAt ℝ (pnFS n) P := (pnFS_clm n).differentiableAt
  rw [extDeriv_apply hdiff]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hfd : fderiv ℝ (fun x => pnFS n x (i.removeNth v)) P (v i) = pnFS n (v i) (i.removeNth v) := by
    have h := fderiv_continuousAlternatingMap_apply_apply (f := pnFS n)
      (g := fun j (_ : HSpace n) => i.removeNth v j) (x := P) hdiff
      (fun j => differentiableAt_const _) (v i)
    have hF : fderiv ℝ (pnFS n) P = pnFS_clm n := (pnFS_clm n).fderiv
    simp only [fderiv_fun_const, Pi.zero_apply, zero_apply,
      ContinuousAlternatingMap.map_update_zero, Finset.sum_const_zero, add_zero, hF] at h
    exact h
  rw [hfd, pnFS_eq_trace, mul_sub, Matrix.trace_sub, ← mul_assoc, ← mul_assoc]
  have hw : ∀ j, pnM (i.removeNth v j) * pnM P + pnM P * pnM (i.removeNth v j) =
      pnM (i.removeNth v j) := fun j => by
    rw [Fin.removeNth_apply]; exact hv _
  rw [pn_trace_offdiag hP (hv i) (hw 0) (hw 1), pn_trace_offdiag hP (hv i) (hw 1) (hw 0),
    sub_zero, smul_zero]

/-- Stokes for the Fubini-Study form on `Pn n`: its period on the boundary of any smooth 3-chain
in `Pn n` vanishes. -/
theorem pn_period_boundary2_eq_zero {n : ℕ} {b : Chain 3 (HSpace n)} (hbX : ChainIn (Pn n) b)
    (hbS : IsSmoothChain b) : period (pnFS n) (boundary 2 b) = 0 := by
  have hsingle : ∀ s : Simplex 3 (HSpace n),
      (∀ t, s t ∈ Pn n) → IsSmoothSimplex s →
      period (pnFS n) (boundary 2 (Finsupp.single s 1)) = 0 := by
    intro s hsX hsS
    rw [stokes_simplex (pnFS n) (pn_contDiff_FS n) hsS]
    let g := simplexExtension s
    have hg_eq : g = Classical.choose hsS := by simp [g, simplexExtension, hsS]
    have hspec := Classical.choose_spec hsS
    have hg_diff : Differentiable ℝ g := by
      rw [hg_eq]; exact (hspec.1 1).differentiable one_ne_zero
    have hgX : ∀ t ∈ S_wp_hodge_conjecture.stdSimplex 3, g t ∈ Pn n := by
      intro t ht
      have h1 : g t = s (toBary t ht) := by
        rw [hg_eq]; simpa [toBary_succ] using hspec.2 (toBary t ht)
      rw [h1]
      exact hsX _
    have hfront : volume (S_wp_hodge_conjecture.stdSimplex 3 \
        interior (S_wp_hodge_conjecture.stdSimplex 3)) = 0 := by
      refine measure_mono_null ?_ ((convex_stdSimplex 3).addHaar_frontier volume)
      intro t ht
      exact ⟨subset_closure ht.1, ht.2⟩
    have hae : S_wp_hodge_conjecture.stdSimplex 3 =ᵐ[volume]
        interior (S_wp_hodge_conjecture.stdSimplex 3) := by
      rw [MeasureTheory.ae_eq_set]
      refine ⟨hfront, ?_⟩
      rw [Set.sdiff_eq_empty.mpr interior_subset, measure_empty]
    rw [setIntegral_congr_set hae]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
    have hev : ∀ᶠ x in nhds t, g x ∈ Pn n :=
      Filter.eventually_of_mem (isOpen_interior.mem_nhds ht) fun x hx => hgX x (interior_subset hx)
    exact pn_extDeriv_FS_eq_zero (pn_idem (hgX t (interior_subset ht))) _
      fun i => pn_tangent_offdiag hg_diff.differentiableAt hev _
  have hsum_b : b = ∑ s ∈ b.support, (b s) • Finsupp.single s (1 : ℚ) := by
    conv_lhs => rw [← Finsupp.sum_single b]
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp [Finsupp.smul_single]
  rw [hsum_b, map_sum]
  have hper_sum : ∀ (S : Finset (Simplex 3 (HSpace n)))
      (f : Simplex 3 (HSpace n) → Chain 2 (HSpace n)),
      period (pnFS n) (∑ s ∈ S, f s) = ∑ s ∈ S, period (pnFS n) (f s) := by
    intro S f
    classical
    induction S using Finset.induction_on with
    | empty => simp [period]
    | insert a S ha ih => rw [Finset.sum_insert ha, period_add, ih, Finset.sum_insert ha]
  rw [hper_sum]
  refine Finset.sum_eq_zero fun s hs => ?_
  have hne : b s ≠ 0 := Finsupp.mem_support_iff.mp hs
  rw [map_smul, period_smul, hsingle s (hbX s hne) (hbS s hne), mul_zero]

/-! ### Matrix actions on projective points -/

/-- `A P A*` for a rectangular matrix `A`. -/
def pnConj {r n : ℕ} (A : Fin (r + 1) → Fin (n + 1) → ℂ) (P : HSpace n) : HSpace r :=
  fun ij => ∑ a, ∑ b, A ij.1 a * P (a, b) * star (A ij.2 b)

/-- Trace of a point of `HSpace r`. -/
def pnTr {r : ℕ} (Q : HSpace r) : ℂ := ∑ i, Q (i, i)

/-- `A z`. -/
def pnVec {r n : ℕ} (A : Fin (r + 1) → Fin (n + 1) → ℂ) (z : Fin (n + 1) → ℂ) : Fin (r + 1) → ℂ :=
  fun i => ∑ a, A i a * z a

/-- The normalised action `P ↦ A P A* / tr (A P A*)`, with the trace clamped below by `δ / 2`. -/
noncomputable def pnAct {r n : ℕ} (δ : ℝ) (A : Fin (r + 1) → Fin (n + 1) → ℂ) (P : HSpace n) :
    HSpace r :=
  fun ij => (((p1b_posClamp δ (pnTr (pnConj A P)).re)⁻¹ : ℝ) : ℂ) * pnConj A P ij

lemma pn_normSum {n : ℕ} (z : Fin (n + 1) → ℂ) :
    ∑ j, z j * star (z j) = ((∑ j, Complex.normSq (z j) : ℝ) : ℂ) := by
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.mul_conj]

lemma pn_normSq_sum_pos {n : ℕ} {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) :
    0 < ∑ j, Complex.normSq (z j) := by
  obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra! h
    exact hz (funext h)
  exact lt_of_lt_of_le (Complex.normSq_pos.2 hi)
    (Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (z j)) (Finset.mem_univ i))

lemma pnConj_projPt {r n : ℕ} (A : Fin (r + 1) → Fin (n + 1) → ℂ) (z : Fin (n + 1) → ℂ) :
    pnConj A (projPt z) = fun ij =>
      pnVec A z ij.1 * star (pnVec A z ij.2) / (∑ l, z l * star (z l)) := by
  funext ij
  simp only [pnConj, projPt, pnVec, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum,
    Finset.sum_div]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

lemma pnTr_conj_projPt {r n : ℕ} (A : Fin (r + 1) → Fin (n + 1) → ℂ) (z : Fin (n + 1) → ℂ) :
    pnTr (pnConj A (projPt z)) =
      (((∑ i, Complex.normSq (pnVec A z i)) / (∑ j, Complex.normSq (z j)) : ℝ) : ℂ) := by
  rw [pnConj_projPt]
  simp only [pnTr]
  rw [← Finset.sum_div, pn_normSum, pn_normSum]
  push_cast
  rfl

lemma pnAct_projPt {r n : ℕ} {δ : ℝ} (hδ : 0 < δ) (A : Fin (r + 1) → Fin (n + 1) → ℂ)
    {z : Fin (n + 1) → ℂ} (hz : z ≠ 0)
    (h : δ ≤ (∑ i, Complex.normSq (pnVec A z i)) / (∑ j, Complex.normSq (z j))) :
    pnAct δ A (projPt z) = projPt (pnVec A z) := by
  have hSz := pn_normSq_sum_pos hz
  have hSw : 0 < ∑ i, Complex.normSq (pnVec A z i) := by
    by_contra hle
    push Not at hle
    have : (∑ i, Complex.normSq (pnVec A z i)) / (∑ j, Complex.normSq (z j)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hle hSz.le
    linarith
  funext ij
  simp only [pnAct]
  rw [pnTr_conj_projPt, Complex.ofReal_re, p1b_posClamp_eq_self hδ h, pnConj_projPt]
  simp only [projPt]
  rw [pn_normSum, pn_normSum, Complex.ofReal_inv, Complex.ofReal_div]
  have hz' : ((∑ j, Complex.normSq (z j) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hSz.ne'
  have hw' : ((∑ i, Complex.normSq (pnVec A z i) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hSw.ne'
  field_simp

lemma pn_contDiff_act {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r n : ℕ} {δ : ℝ}
    (hδ : 0 < δ) {A : E → Fin (r + 1) → Fin (n + 1) → ℂ} (k : ℕ)
    (hA : ∀ i a, ContDiff ℝ k (fun x => A x i a)) :
    ContDiff ℝ k (fun p : E × HSpace n => pnAct δ (A p.1) p.2) := by
  have hconj : ∀ ij : Fin (r + 1) × Fin (r + 1),
      ContDiff ℝ k (fun p : E × HSpace n => pnConj (A p.1) p.2 ij) := fun ij =>
    ContDiff.sum fun a _ => ContDiff.sum fun b _ =>
      (((hA ij.1 a).comp contDiff_fst).mul ((contDiff_apply ℝ ℂ (a, b)).comp contDiff_snd)).mul
        (Complex.conjCLE.contDiff.comp ((hA ij.2 b).comp contDiff_fst))
  have htr : ContDiff ℝ k (fun p : E × HSpace n => (pnTr (pnConj (A p.1) p.2)).re) :=
    Complex.reCLM.contDiff.comp (ContDiff.sum fun i _ => hconj (i, i))
  have hcl : ContDiff ℝ k (fun p : E × HSpace n =>
      (p1b_posClamp δ (pnTr (pnConj (A p.1) p.2)).re)⁻¹) :=
    ((p1b_contDiff_posClamp δ k).comp htr).inv fun p =>
      (lt_of_lt_of_le (half_pos hδ) (p1b_half_le_posClamp hδ)).ne'
  exact contDiff_pi.2 fun ij => (Complex.ofRealCLM.contDiff.comp hcl).mul (hconj ij)

/-- The coordinate embedding `ℂ^2 → ℂ^(n+1)` onto the first two coordinates. -/
def pnB (n : ℕ) : Fin (n + 1) → Fin 2 → ℂ := fun i a => if i.val = a.val then 1 else 0

/-- The block embedding `Q ↦ B Q B*` of `HSpace 1` into `HSpace n`, as a continuous linear map. -/
noncomputable def pnEmb (n : ℕ) : HSpace 1 →L[ℝ] HSpace n :=
  LinearMap.toContinuousLinearMap
    { toFun := pnConj (pnB n)
      map_add' := fun P Q => by
        funext ij
        simp only [pnConj, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c P => by
        funext ij
        simp only [pnConj, Pi.smul_apply, Complex.real_smul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        ring }

lemma pnEmb_apply {n : ℕ} (Q : HSpace 1) : pnEmb n Q = pnConj (pnB n) Q := rfl

lemma pnVec_B {n : ℕ} (w : Fin 2 → ℂ) (i : Fin (n + 2)) :
    pnVec (pnB (n + 1)) w i = if i.val = 0 then w 0 else if i.val = 1 then w 1 else 0 := by
  simp only [pnVec, pnB]
  split_ifs <;> simp_all

lemma pnVec_B_normSq {n : ℕ} (w : Fin 2 → ℂ) :
    ∑ i, Complex.normSq (pnVec (pnB (n + 1)) w i) = ∑ j, Complex.normSq (w j) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_two]
  simp only [pnVec_B, Fin.val_zero, Fin.val_succ, if_true, Fin.succ_zero_eq_one, Fin.val_one]
  have hrest : ∀ j : Fin n, (if j.val + 1 + 1 = 0 then w 0 else if j.val + 1 + 1 = 1 then w 1 else 0)
      = 0 := fun j => by rw [if_neg (by omega), if_neg (by omega)]
  simp only [show (1 : ℕ) ≠ 0 from one_ne_zero, if_false, hrest,
    Complex.normSq_zero, Finset.sum_const_zero, add_zero]

/-- `pnM (A P A*) = A (pnM P) A^H`. -/
lemma pnM_conj {r n : ℕ} (A : Fin (r + 1) → Fin (n + 1) → ℂ) (P : HSpace n) :
    pnM (pnConj A P) = Matrix.of A * pnM P * (Matrix.of A).conjTranspose := by
  ext i j
  simp only [pnM, pnConj, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_mul]

lemma pnB_isometry {n : ℕ} :
    (Matrix.of (pnB (n + 1))).conjTranspose * Matrix.of (pnB (n + 1)) = 1 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, pnB, Matrix.one_apply]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  have hrest : ∀ j : Fin n, star (if (j.succ.succ : Fin (n + 2)).val = a.val then (1 : ℂ) else 0) *
      (if (j.succ.succ : Fin (n + 2)).val = b.val then 1 else 0) = 0 := fun j => by
    have ha := a.isLt
    rw [if_neg (by simp only [Fin.val_succ]; omega), star_zero, zero_mul]
  rw [Finset.sum_eq_zero fun j _ => hrest j, add_zero]
  fin_cases a <;> fin_cases b <;> simp

/-- The block embedding carries the Fubini-Study form of `CP^1` to that of `CP^(n+1)`. -/
lemma pnFS_emb {n : ℕ} (Q : HSpace 1) (v : Fin 2 → HSpace 1) :
    pnFS (n + 1) (pnEmb (n + 1) Q) (fun i => pnEmb (n + 1) (v i)) = p1_omegaFS Q v := by
  rw [← pnFS_one_apply, pnFS_eq_trace, pnFS_eq_trace]
  simp only [pnEmb_apply, pnM_conj]
  set B := Matrix.of (pnB (n + 1))
  have hB : B.conjTranspose * B = 1 := pnB_isometry
  have e1 : ∀ X Y : Matrix (Fin 2) (Fin 2) ℂ,
      B * X * B.conjTranspose * (B * Y * B.conjTranspose) = B * (X * Y) * B.conjTranspose := by
    intro X Y
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc B.conjTranspose B, hB, Matrix.one_mul]
  rw [e1, e1, ← Matrix.sub_mul, ← Matrix.mul_sub, e1, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hB,
    Matrix.one_mul]

/-! ### A projection centre missing the cycle -/

/-- The 2-by-2 minor of `L` on the first two coordinates. -/
def pnDet {n : ℕ} (L : Fin 2 → Fin (n + 2) → ℂ) : ℂ := L 0 0 * L 1 1 - L 0 1 * L 1 0

/-- Generic projection centre: two linear forms without common zero on the carrier of `c`, whose
minor on the first two coordinates is invertible (uses @Baseball6438's `ae_avoids_carrier`). -/
lemma pn_exists_centre {n : ℕ} {c : Chain 2 (HSpace (n + 1))} (hcS : IsSmoothChain c) :
    ∃ L : Fin 2 → Fin (n + 2) → ℂ, pnDet L ≠ 0 ∧
      ∀ z : Fin (n + 2) → ℂ, z ≠ 0 → projPt z ∈ OMA.HodgeChainAvoidance.carrier c →
        pnVec L z ≠ 0 := by
  have hae := OMA.HodgeChainAvoidance.ae_avoids_carrier (n := n + 1) (k := 1) (c := c) hcS
  let U : Set (Fin 2 → Fin (n + 2) → ℂ) := {L | pnDet L ≠ 0}
  have hU : IsOpen U := isOpen_ne_fun (by unfold pnDet; fun_prop) continuous_const
  have hUne : U.Nonempty := ⟨fun i a => if i.val = a.val then 1 else 0, by simp [U, pnDet]⟩
  by_contra hall
  push Not at hall
  have hsub : U ⊆ {L : Fin 2 → Fin (n + 2) → ℂ | ¬ ∀ z : Fin (n + 2) → ℂ, z ≠ 0 →
      projPt z ∈ OMA.HodgeChainAvoidance.carrier c → ∃ j, (∑ i, L j i * z i) ≠ 0} := by
    intro L hL hgood
    obtain ⟨z, hz, hzc, hLz⟩ := hall L hL
    obtain ⟨j, hj⟩ := hgood z hz hzc
    exact hj (congrFun hLz j)
  exact (hU.measure_pos Measure.addHaar hUne).ne' (measure_mono_null hsub (ae_iff.1 hae))

lemma pn_exists_lower {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsCompact S) {f : X → ℝ}
    (hf : Continuous f) (hpos : ∀ x ∈ S, 0 < f x) : ∃ δ, 0 < δ ∧ ∀ x ∈ S, δ ≤ f x := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun x hx => hx.elim⟩
  · obtain ⟨x₀, hx₀, hmin⟩ := hS.exists_isMinOn hne hf.continuousOn
    exact ⟨f x₀, hpos x₀ hx₀, fun x hx => hmin hx⟩

lemma pn_isCompact_carrier {n : ℕ} (c : Chain 2 (HSpace n)) :
    IsCompact (OMA.HodgeChainAvoidance.carrier (j := 2) c) := by
  have : CompactSpace (BarySimplex 2) := sdh_compactSpace_barySimplex 2
  have heq : OMA.HodgeChainAvoidance.carrier (j := 2) c = ⋃ s : ↥c.support, Set.range s.val := by
    ext p
    simp [OMA.HodgeChainAvoidance.carrier, Set.mem_iUnion, Set.mem_range]
  rw [heq]
  exact isCompact_iUnion fun s => isCompact_range s.val.continuous

lemma pn_chainIn_carrier {n : ℕ} (c : Chain 2 (HSpace n)) :
    ChainIn (OMA.HodgeChainAvoidance.carrier (j := 2) c) c :=
  fun s hs t => ⟨⟨s, Finsupp.mem_support_iff.2 hs⟩, t, rfl⟩

lemma pn_pushChain_congr {k : ℕ} {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {f g : C(E, F)} {X : Set E} (hfg : ∀ x ∈ X, f x = g x) {c : Chain k E} (hc : ChainIn X c) :
    pushChain f c = pushChain g c := by
  unfold pushChain
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
  refine Finsupp.sum_congr fun s hs => ?_
  have h : pushSimplex f s = pushSimplex g s :=
    ContinuousMap.ext fun t => hfg _ (hc s (Finsupp.mem_support_iff.1 hs) t)
  rw [h]

/-! ### The projection onto the first coordinate line along the centre -/

/-- Inverse of the minor. -/
noncomputable def pnNinv {n : ℕ} (L : Fin 2 → Fin (n + 2) → ℂ) : Fin 2 → Fin 2 → ℂ :=
  fun i c => (pnDet L)⁻¹ * (![![L 1 1, -L 0 1], ![-L 1 0, L 0 0]] i c)

/-- `K = N⁻¹ L`: same kernel as `L`, identity on the first two coordinates. -/
noncomputable def pnK {n : ℕ} (L : Fin 2 → Fin (n + 2) → ℂ) : Fin 2 → Fin (n + 2) → ℂ :=
  fun i a => ∑ c, pnNinv L i c * L c a

lemma pnVec_comb {r n : ℕ} (A : Fin (r + 1) → Fin (n + 1) → ℂ) (α β : ℂ) (u v : Fin (n + 1) → ℂ) :
    pnVec A (fun i => α * u i + β * v i) = fun i => α * pnVec A u i + β * pnVec A v i := by
  funext i
  simp only [pnVec, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun a _ => ?_ <;> ring

lemma pnK_B {n : ℕ} {L : Fin 2 → Fin (n + 2) → ℂ} (hd : pnDet L ≠ 0) (w : Fin 2 → ℂ) :
    pnVec (pnK L) (pnVec (pnB (n + 1)) w) = w := by
  funext i
  show ∑ a, pnK L i a * pnVec (pnB (n + 1)) w a = w i
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  have hrest : ∀ j : Fin n, pnK L i j.succ.succ * pnVec (pnB (n + 1)) w j.succ.succ = 0 := fun j => by
    rw [pnVec_B, if_neg (by simp only [Fin.val_succ]; omega),
      if_neg (by simp only [Fin.val_succ]; omega), mul_zero]
  rw [Finset.sum_eq_zero fun j _ => hrest j, add_zero, pnVec_B, pnVec_B]
  simp only [Fin.val_zero, if_true, Fin.succ_zero_eq_one, Fin.val_one,
    show (0 : ℕ) + 1 ≠ 0 from one_ne_zero, if_false]
  simp only [pnK, pnNinv, Fin.sum_univ_two]
  unfold pnDet at hd ⊢
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    ring
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    field_simp
    ring

lemma pnK_vec {n : ℕ} (L : Fin 2 → Fin (n + 2) → ℂ) (z : Fin (n + 2) → ℂ) (i : Fin 2) :
    pnVec (pnK L) z i = ∑ c, pnNinv L i c * pnVec L z c := by
  simp only [pnVec, pnK, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
  ring

lemma pnK_vec_eq_zero {n : ℕ} {L : Fin 2 → Fin (n + 2) → ℂ} (hd : pnDet L ≠ 0)
    {z : Fin (n + 2) → ℂ} (h : pnVec (pnK L) z = 0) : pnVec L z = 0 := by
  have h0 := pnK_vec L z 0
  have h1 := pnK_vec L z 1
  rw [congrFun h 0] at h0
  rw [congrFun h 1] at h1
  simp only [Pi.zero_apply, pnNinv, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h0 h1
  have hdi : (pnDet L)⁻¹ ≠ 0 := inv_ne_zero hd
  have e0 : L 1 1 * pnVec L z 0 - L 0 1 * pnVec L z 1 = 0 := by
    have := h0.symm
    rw [mul_assoc, mul_assoc, ← mul_add] at this
    linear_combination (mul_eq_zero.1 this).resolve_left hdi
  have e1 : -L 1 0 * pnVec L z 0 + L 0 0 * pnVec L z 1 = 0 := by
    have := h1.symm
    rw [mul_assoc, mul_assoc, ← mul_add] at this
    linear_combination (mul_eq_zero.1 this).resolve_left hdi
  unfold pnDet at hd
  funext i
  fin_cases i
  · have : (L 0 0 * L 1 1 - L 0 1 * L 1 0) * pnVec L z 0 = 0 := by
      linear_combination L 0 0 * e0 + L 0 1 * e1
    exact (mul_eq_zero.1 this).resolve_left hd
  · have : (L 0 0 * L 1 1 - L 0 1 * L 1 0) * pnVec L z 1 = 0 := by
      linear_combination L 1 0 * e0 + L 1 1 * e1
    exact (mul_eq_zero.1 this).resolve_left hd

/-- The straight-line homotopy `M t = (1 - t) I + t B K` from the identity to the projection. -/
noncomputable def pnMt {n : ℕ} (L : Fin 2 → Fin (n + 2) → ℂ) (t : ℝ) :
    Fin (n + 2) → Fin (n + 2) → ℂ :=
  fun i a => (if i = a then 1 else 0) +
    (t : ℂ) * ((∑ b, pnB (n + 1) i b * pnK L b a) - (if i = a then 1 else 0))

lemma pnMt_vec {n : ℕ} (L : Fin 2 → Fin (n + 2) → ℂ) (t : ℝ) (z : Fin (n + 2) → ℂ) :
    pnVec (pnMt L t) z =
      fun i => (1 - (t : ℂ)) * z i + (t : ℂ) * pnVec (pnB (n + 1)) (pnVec (pnK L) z) i := by
  funext i
  have hid : ∑ a, (if i = a then (1 : ℂ) else 0) * z a = z i := by
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hBK : ∑ a, (∑ b, pnB (n + 1) i b * pnK L b a) * z a =
      pnVec (pnB (n + 1)) (pnVec (pnK L) z) i := by
    simp only [pnVec, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    ring
  simp only [pnVec, pnMt, add_mul, mul_sub, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    mul_assoc, ← Finset.mul_sum]
  rw [hid, ← pnVec, hBK]
  simp only [pnVec]
  ring

lemma pnK_Mt {n : ℕ} {L : Fin 2 → Fin (n + 2) → ℂ} (hd : pnDet L ≠ 0) (t : ℝ) (z : Fin (n + 2) → ℂ) :
    pnVec (pnK L) (pnVec (pnMt L t) z) = pnVec (pnK L) z := by
  rw [pnMt_vec, pnVec_comb, pnK_B hd]
  funext i
  ring

lemma pnVec_zero {r n : ℕ} (A : Fin (r + 1) → Fin (n + 1) → ℂ) : pnVec A 0 = 0 := by
  funext i
  simp [pnVec]

lemma pnMt_vec_ne_zero {n : ℕ} {L : Fin 2 → Fin (n + 2) → ℂ} (hd : pnDet L ≠ 0) (t : ℝ)
    {z : Fin (n + 2) → ℂ} (hK : pnVec (pnK L) z ≠ 0) : pnVec (pnMt L t) z ≠ 0 := by
  intro h
  apply hK
  rw [← pnK_Mt hd t z, h, pnVec_zero]

lemma pn_contDiff_Mt {n : ℕ} (L : Fin 2 → Fin (n + 2) → ℂ) (i a : Fin (n + 2)) (r : ℕ) :
    ContDiff ℝ r (fun t : ℝ => pnMt L t i a) :=
  contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)

lemma pn_contDiff_trConj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r n : ℕ}
    {A : E → Fin (r + 1) → Fin (n + 1) → ℂ} (k : ℕ) (hA : ∀ i a, ContDiff ℝ k (fun x => A x i a)) :
    ContDiff ℝ k (fun p : E × HSpace n => (pnTr (pnConj (A p.1) p.2)).re) :=
  Complex.reCLM.contDiff.comp (ContDiff.sum fun i _ => ContDiff.sum fun a _ => ContDiff.sum fun b _ =>
    (((hA i a).comp contDiff_fst).mul ((contDiff_apply ℝ ℂ (a, b)).comp contDiff_snd)).mul
      (Complex.conjCLE.contDiff.comp ((hA i b).comp contDiff_fst)))

lemma pn_act_eq_of_le {r n : ℕ} {δ : ℝ} (hδ : 0 < δ) (A : Fin (r + 1) → Fin (n + 1) → ℂ)
    {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) (h : δ ≤ (pnTr (pnConj A (projPt z))).re) :
    pnAct δ A (projPt z) = projPt (pnVec A z) := by
  rw [pnTr_conj_projPt, Complex.ofReal_re] at h
  exact pnAct_projPt hδ A hz h

lemma pnEmb_projPt {n : ℕ} (w : Fin 2 → ℂ) :
    pnEmb (n + 1) (projPt w) = projPt (pnVec (pnB (n + 1)) w) := by
  rw [pnEmb_apply, pnConj_projPt]
  funext ij
  simp only [projPt]
  rw [pn_normSum (pnVec (pnB (n + 1)) w), pn_normSum w, pnVec_B_normSq]

/-! ### Periods under the block embedding -/

lemma pn_period_sum {n j : ℕ} (ω : AmbientForm (HSpace n) j) {ι : Type*} (S : Finset ι)
    (f : ι → Chain j (HSpace n)) : period ω (∑ s ∈ S, f s) = ∑ s ∈ S, period ω (f s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [period]
  | insert a S ha ih => rw [Finset.sum_insert ha, period_add, ih, Finset.sum_insert ha]

lemma pn_period_single {n j : ℕ} (ω : AmbientForm (HSpace n) j) (s : Simplex j (HSpace n)) :
    period ω (Finsupp.single s 1) = simplexPeriod ω s := by
  unfold period
  rw [Finsupp.sum_single_index (by simp)]
  simp

lemma pn_simplexPeriod_emb {n : ℕ} {s : Simplex 2 (HSpace 1)} (hs : IsSmoothSimplex s) :
    simplexPeriod (pnFS (n + 1)) (pushSimplex ⟨pnEmb (n + 1), (pnEmb (n + 1)).continuous⟩ s) =
      simplexPeriod p1_omegaFS s := by
  let g := simplexExtension s
  have hg_eq : g = Classical.choose hs := by simp [g, simplexExtension, hs]
  have hspec := Classical.choose_spec hs
  have hg_cd : ∀ r : ℕ, ContDiff ℝ r g := by rw [hg_eq]; exact hspec.1
  have hgs : ∀ t : BarySimplex 2, g (fun i => t.val i.succ) = s t := by rw [hg_eq]; exact hspec.2
  rw [simplexPeriod_eq_of_extension (pnFS (n + 1)) (g := fun u => pnEmb (n + 1) (g u))
    (fun r => (pnEmb (n + 1)).contDiff.comp (hg_cd r))
    (fun t => by simp only [pushSimplex, ContinuousMap.comp_apply, ContinuousMap.coe_mk]; rw [hgs])]
  show _ = ∫ t in S_wp_hodge_conjecture.stdSimplex 2,
    p1_omegaFS (g t) (fun i => fderiv ℝ g t (Pi.single i (1 : ℝ)))
  refine setIntegral_congr_fun (measurableSet_stdSimplex 2) fun t _ => ?_
  have hfd : fderiv ℝ (fun u => pnEmb (n + 1) (g u)) t = (pnEmb (n + 1)).comp (fderiv ℝ g t) :=
    ((pnEmb (n + 1)).hasFDerivAt.comp t
      ((hg_cd 1).differentiable one_ne_zero t).hasFDerivAt).fderiv
  simp only [hfd, ContinuousLinearMap.comp_apply]
  exact pnFS_emb _ _

lemma pn_period_emb {n : ℕ} {c : Chain 2 (HSpace 1)} (hc : IsSmoothChain c) :
    period (pnFS (n + 1)) (pushChain ⟨pnEmb (n + 1), (pnEmb (n + 1)).continuous⟩ c) =
      period p1_omegaFS c := by
  have hsum : c = ∑ s ∈ c.support, (c s) • Finsupp.single s (1 : ℚ) := by
    conv_lhs => rw [← Finsupp.sum_single c]
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp [Finsupp.smul_single]
  rw [hsum, map_sum, pn_period_sum, pn_period_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [map_smul, period_smul, period_smul, pushChain_single, pn_period_single, pn_period_single,
    pn_simplexPeriod_emb (hc s (Finsupp.mem_support_iff.1 hs))]

/-! ### The homotopy, the projection and the embedding as continuous maps -/

/-- The homotopy `(t, P) ↦ M_t P M_t* / tr` (clamped). -/
noncomputable def pnHom {n : ℕ} (L : Fin 2 → Fin (n + 2) → ℂ) {δ : ℝ} (hδ : 0 < δ) :
    C(ℝ × HSpace (n + 1), HSpace (n + 1)) :=
  ⟨fun p => pnAct δ (pnMt L p.1) p.2,
    (pn_contDiff_act hδ 0 fun i a => pn_contDiff_Mt L i a 0).continuous⟩

lemma pn_contDiff_hom {n : ℕ} (L : Fin 2 → Fin (n + 2) → ℂ) {δ : ℝ} (hδ : 0 < δ) (r : ℕ) :
    ContDiff ℝ r (pnHom L hδ) :=
  pn_contDiff_act hδ r fun i a => pn_contDiff_Mt L i a r

lemma pn_contDiff_trConj_const {r n : ℕ} (A : Fin (r + 1) → Fin (n + 1) → ℂ) (k : ℕ) :
    ContDiff ℝ k (fun P : HSpace n => (pnTr (pnConj A P)).re) :=
  Complex.reCLM.contDiff.comp (ContDiff.sum fun _ _ => ContDiff.sum fun a _ => ContDiff.sum fun b _ =>
    (contDiff_const.mul (contDiff_apply ℝ ℂ (a, b))).mul contDiff_const)

lemma pn_contDiff_act_const {r n : ℕ} {δ : ℝ} (hδ : 0 < δ) (A : Fin (r + 1) → Fin (n + 1) → ℂ)
    (k : ℕ) : ContDiff ℝ k (fun P : HSpace n => pnAct δ A P) := by
  have hconj : ∀ ij : Fin (r + 1) × Fin (r + 1), ContDiff ℝ k (fun P : HSpace n => pnConj A P ij) :=
    fun ij => ContDiff.sum fun a _ => ContDiff.sum fun b _ =>
      (contDiff_const.mul (contDiff_apply ℝ ℂ (a, b))).mul contDiff_const
  have hcl : ContDiff ℝ k (fun P : HSpace n => (p1b_posClamp δ (pnTr (pnConj A P)).re)⁻¹) :=
    ((p1b_contDiff_posClamp δ k).comp (pn_contDiff_trConj_const A k)).inv fun P =>
      (lt_of_lt_of_le (half_pos hδ) (p1b_half_le_posClamp hδ)).ne'
  exact contDiff_pi.2 fun ij => (Complex.ofRealCLM.contDiff.comp hcl).mul (hconj ij)

lemma pn_contDiff_projK {n : ℕ} (L : Fin 2 → Fin (n + 2) → ℂ) {δ : ℝ} (hδ : 0 < δ) (r : ℕ) :
    ContDiff ℝ r (fun P : HSpace (n + 1) => pnAct δ (pnK L) P) :=
  pn_contDiff_act_const hδ (pnK L) r

/-- The projection `P ↦ K P K* / tr` onto `CP^1` (clamped). -/
noncomputable def pnG {n : ℕ} (L : Fin 2 → Fin (n + 2) → ℂ) {δ : ℝ} (hδ : 0 < δ) :
    C(HSpace (n + 1), HSpace 1) :=
  ⟨fun P => pnAct δ (pnK L) P, (pn_contDiff_projK L hδ 0).continuous⟩

/-- The block embedding as a continuous map. -/
noncomputable def pnF (n : ℕ) : C(HSpace 1, HSpace (n + 1)) :=
  ⟨pnEmb (n + 1), (pnEmb (n + 1)).continuous⟩

section PnPointwise

variable {n : ℕ} {L : Fin 2 → Fin (n + 2) → ℂ} {δ : ℝ} (hδ : 0 < δ) {z : Fin (n + 2) → ℂ}

lemma pnHom_zero (hδone : δ ≤ 1) (hz : z ≠ 0) : pnHom L hδ (0, projPt z) = projPt z := by
  have hv : pnVec (pnMt L 0) z = z := by
    rw [pnMt_vec]; funext i; push_cast; ring
  show pnAct δ (pnMt L 0) (projPt z) = projPt z
  rw [pn_act_eq_of_le hδ _ hz (by
    rw [pnTr_conj_projPt, Complex.ofReal_re, hv, div_self (pn_normSq_sum_pos hz).ne']
    exact hδone), hv]

lemma pnHom_mem (hd : pnDet L ≠ 0) {t : ℝ} (hz : z ≠ 0) (hK : pnVec (pnK L) z ≠ 0)
    (hb : δ ≤ (pnTr (pnConj (pnMt L t) (projPt z))).re) : pnHom L hδ (t, projPt z) ∈ Pn (n + 1) := by
  show pnAct δ (pnMt L t) (projPt z) ∈ Pn (n + 1)
  rw [pn_act_eq_of_le hδ _ hz hb]
  exact ⟨_, pnMt_vec_ne_zero hd t hK, rfl⟩

lemma pnHom_one (hz : z ≠ 0) (hb1 : δ ≤ (pnTr (pnConj (pnMt L 1) (projPt z))).re)
    (hb2 : δ ≤ (pnTr (pnConj (pnK L) (projPt z))).re) :
    pnHom L hδ (1, projPt z) = pnF n (pnG L hδ (projPt z)) := by
  have hv : pnVec (pnMt L 1) z = pnVec (pnB (n + 1)) (pnVec (pnK L) z) := by
    rw [pnMt_vec]; funext i; push_cast; ring
  show pnAct δ (pnMt L 1) (projPt z) = pnEmb (n + 1) (pnAct δ (pnK L) (projPt z))
  rw [pn_act_eq_of_le hδ _ hz hb1, pn_act_eq_of_le hδ _ hz hb2, hv, pnEmb_projPt]

lemma pnG_mem (hz : z ≠ 0) (hK : pnVec (pnK L) z ≠ 0)
    (hb2 : δ ≤ (pnTr (pnConj (pnK L) (projPt z))).re) : pnG L hδ (projPt z) ∈ CP1 := by
  show pnAct δ (pnK L) (projPt z) ∈ CP1
  rw [pn_act_eq_of_le hδ _ hz hb2]
  exact ⟨_, hK, rfl⟩

end PnPointwise

lemma pnF_mem {n : ℕ} {Q : HSpace 1} (hQ : Q ∈ CP1) : pnF n Q ∈ Pn (n + 1) := by
  obtain ⟨w, hw, rfl⟩ := hQ
  show pnEmb (n + 1) (projPt w) ∈ Pn (n + 1)
  rw [pnEmb_projPt]
  refine ⟨_, fun h0 => ?_, rfl⟩
  have := pnVec_B_normSq (n := n) w
  rw [h0] at this
  simp only [Pi.zero_apply, map_zero, Finset.sum_const_zero] at this
  exact (pn_normSq_sum_pos hw).ne' this.symm

/-- A uniform lower bound for all the traces on the (compact) carrier. -/
lemma pn_exists_delta {n : ℕ} {c : Chain 2 (HSpace (n + 1))} (hcX : ChainIn (Pn (n + 1)) c)
    {L : Fin 2 → Fin (n + 2) → ℂ} (hd : pnDet L ≠ 0)
    (hKz : ∀ z : Fin (n + 2) → ℂ, z ≠ 0 → projPt z ∈ OMA.HodgeChainAvoidance.carrier (j := 2) c →
      pnVec (pnK L) z ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z : Fin (n + 2) → ℂ, z ≠ 0 →
        projPt z ∈ OMA.HodgeChainAvoidance.carrier (j := 2) c →
        δ ≤ (pnTr (pnConj (pnMt L t) (projPt z))).re) ∧
      (∀ z : Fin (n + 2) → ℂ, z ≠ 0 → projPt z ∈ OMA.HodgeChainAvoidance.carrier (j := 2) c →
        δ ≤ (pnTr (pnConj (pnK L) (projPt z))).re) := by
  have hCz : ∀ P ∈ OMA.HodgeChainAvoidance.carrier (j := 2) c,
      ∃ z : Fin (n + 2) → ℂ, z ≠ 0 ∧ projPt z = P := by
    rintro P ⟨⟨s, hs⟩, t, rfl⟩
    exact hcX s (Finsupp.mem_support_iff.1 hs) t
  have hφc : Continuous (fun p : ℝ × HSpace (n + 1) => (pnTr (pnConj (pnMt L p.1) p.2)).re) :=
    (pn_contDiff_trConj 0 fun i a => pn_contDiff_Mt L i a 0).continuous
  obtain ⟨δ₁, hδ₁, hδ₁le⟩ := pn_exists_lower
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (pn_isCompact_carrier c)) hφc (by
      rintro ⟨t, P⟩ ⟨-, hP⟩
      obtain ⟨z, hz, rfl⟩ := hCz P hP
      show 0 < (pnTr (pnConj (pnMt L t) (projPt z))).re
      rw [pnTr_conj_projPt, Complex.ofReal_re]
      exact div_pos (pn_normSq_sum_pos (pnMt_vec_ne_zero hd t (hKz z hz hP))) (pn_normSq_sum_pos hz))
  have hψc : Continuous (fun P : HSpace (n + 1) => (pnTr (pnConj (pnK L) P)).re) :=
    (pn_contDiff_trConj_const (pnK L) 0).continuous
  obtain ⟨δ₂, hδ₂, hδ₂le⟩ := pn_exists_lower (pn_isCompact_carrier c) hψc (by
    intro P hP
    obtain ⟨z, hz, rfl⟩ := hCz P hP
    show 0 < (pnTr (pnConj (pnK L) (projPt z))).re
    rw [pnTr_conj_projPt, Complex.ofReal_re]
    exact div_pos (pn_normSq_sum_pos (hKz z hz hP)) (pn_normSq_sum_pos hz))
  refine ⟨min (min δ₁ δ₂) 1, lt_min (lt_min hδ₁ hδ₂) one_pos, min_le_right _ _,
    fun t ht z _ hzC => ((min_le_left _ _).trans (min_le_left _ _)).trans (hδ₁le (t, projPt z) ⟨ht, hzC⟩),
    fun z _ hzC => ((min_le_left _ _).trans (min_le_right _ _)).trans (hδ₂le (projPt z) hzC)⟩

/-! ### Degree-2 de Rham injectivity on `CP^(n+1)` -/

/-- Degree-2 de Rham injectivity on `CP^(n+1)`: a smooth 2-cycle on `Pn (n + 1)` whose
Fubini-Study period vanishes bounds a smooth 3-chain in `Pn (n + 1)`. -/
theorem dri_deg2_Pn {n : ℕ} {c : Chain 2 (HSpace (n + 1))} (hcX : ChainIn (Pn (n + 1)) c)
    (hcS : IsSmoothChain c) (hcC : boundary 1 c = 0) (hper : period (pnFS (n + 1)) c = 0) :
    ∃ b : Chain 3 (HSpace (n + 1)), ChainIn (Pn (n + 1)) b ∧ IsSmoothChain b ∧
      boundary 2 b = c := by
  have hCc := pn_chainIn_carrier c
  have hCz : ∀ P ∈ OMA.HodgeChainAvoidance.carrier (j := 2) c,
      ∃ z : Fin (n + 2) → ℂ, z ≠ 0 ∧ projPt z = P := by
    rintro P ⟨⟨s, hs⟩, t, rfl⟩
    exact hcX s (Finsupp.mem_support_iff.1 hs) t
  obtain ⟨L, hd, hLz⟩ := pn_exists_centre (c := c) hcS
  have hKz : ∀ z : Fin (n + 2) → ℂ, z ≠ 0 → projPt z ∈ OMA.HodgeChainAvoidance.carrier (j := 2) c →
      pnVec (pnK L) z ≠ 0 := fun z hz hzC hK => hLz z hz hzC (pnK_vec_eq_zero hd hK)
  obtain ⟨δ, hδ, hδone, hb1, hb2⟩ := pn_exists_delta hcX hd hKz
  have hH0 : ∀ P ∈ OMA.HodgeChainAvoidance.carrier (j := 2) c,
      homotopyAt (pnHom L hδ) 0 P = ContinuousMap.id _ P := by
    intro P hP
    obtain ⟨z, hz, rfl⟩ := hCz P hP
    exact pnHom_zero hδ hδone hz
  have hHt : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ P ∈ OMA.HodgeChainAvoidance.carrier (j := 2) c,
      pnHom L hδ (t, P) ∈ Pn (n + 1) := by
    intro t ht P hP
    obtain ⟨z, hz, rfl⟩ := hCz P hP
    exact pnHom_mem hδ hd hz (hKz z hz hP) (hb1 t ht z hz hP)
  have hH1 : ∀ P ∈ OMA.HodgeChainAvoidance.carrier (j := 2) c,
      homotopyAt (pnHom L hδ) 1 P = (pnF n).comp (pnG L hδ) P := by
    intro P hP
    obtain ⟨z, hz, rfl⟩ := hCz P hP
    exact pnHom_one hδ hz (hb1 1 ⟨zero_le_one, le_rfl⟩ z hz hP) (hb2 z hz hP)
  have hg : ∀ P ∈ OMA.HodgeChainAvoidance.carrier (j := 2) c, pnG L hδ P ∈ CP1 := by
    intro P hP
    obtain ⟨z, hz, rfl⟩ := hCz P hP
    exact pnG_mem hδ hz (hKz z hz hP) (hb2 z hz hP)
  have hcy : IsCycle c := hcC
  have hPr := boundary_prism_of_isCycle (pnHom L hδ) hcy
  have h0 : pushChain (homotopyAt (pnHom L hδ) 0) c = c := by
    rw [pn_pushChain_congr hH0 hCc, pushChain_id]
  have h1 : pushChain (homotopyAt (pnHom L hδ) 1) c = pushChain (pnF n) (pushChain (pnG L hδ) c) := by
    rw [pn_pushChain_congr hH1 hCc, pushChain_comp]
  have hPrX : ChainIn (Pn (n + 1)) (prism (pnHom L hδ) c) := chainIn_prism _ hHt hCc
  have hPrS : IsSmoothChain (prism (pnHom L hδ) c) := isSmoothChain_prism (pn_contDiff_hom L hδ) hcS
  have hc1X : ChainIn CP1 (pushChain (pnG L hδ) c) := chainIn_pushChain _ (fun P hP => hg P hP) hCc
  have hc1S : IsSmoothChain (pushChain (pnG L hδ) c) :=
    isSmoothChain_pushChain (pn_contDiff_projK L hδ) hcS
  have hc1C : boundary 1 (pushChain (pnG L hδ) c) = 0 := by rw [boundary_pushChain, hcC, map_zero]
  have hper1 : period p1_omegaFS (pushChain (pnG L hδ) c) = 0 := by
    have hs := pn_period_boundary2_eq_zero hPrX hPrS
    rw [hPr, h1, h0, period_sub, hper, sub_zero] at hs
    rw [← pn_period_emb (n := n) hc1S]
    exact hs
  obtain ⟨b₁, hb₁X, hb₁S, hb₁⟩ := dri_deg2_P1 hc1X hc1S hc1C hper1
  refine ⟨pushChain (pnF n) b₁ - prism (pnHom L hδ) c,
    cs_chainIn_sub (chainIn_pushChain _ (fun Q hQ => pnF_mem hQ) hb₁X) hPrX,
    isSmoothChain_sub (isSmoothChain_pushChain (fun r => (pnEmb (n + 1)).contDiff) hb₁S) hPrS, ?_⟩
  rw [map_sub, boundary_pushChain, hb₁, hPr, h1, h0, sub_sub_cancel]

end PnDeg2


/-! ## Stokes for forms closed along `X` (Claude)

`ClosedAlong X ω`: the exterior derivative of `ω` vanishes on the coordinate tangent vectors of
every differentiable simplex map into `X`, at interior points. This is exactly what Stokes needs,
with no smoothness or chart structure assumed on `X`.
`period_boundary_eq_zero_of_closedAlong`: such forms have zero period on boundaries of smooth chains
in `X` (any `X`, any degree); `..._continuous_...`: the same for continuous bounding chains when
`SmoothProj n d X`. Instances: `closedAlong_of_offDiagonalTest` (the Bridge's test forms) and
`pnFS_closedAlong` (Fubini-Study along any subset of `Pn n`). Corollary: `pn_deg2_bounds_iff`. -/

section ClosedAlongStokes

/-- `ω` is closed along `X`. -/
def ClosedAlong {n m : ℕ} (X : Set (HSpace n)) (ω : AmbientForm (HSpace n) m) : Prop :=
  ∀ g : Param (m + 1) → HSpace n, Differentiable ℝ g →
    (∀ t ∈ S_wp_hodge_conjecture.stdSimplex (m + 1), g t ∈ X) →
    ∀ t ∈ interior (S_wp_hodge_conjecture.stdSimplex (m + 1)),
      extDeriv ω (g t) (fun i => fderiv ℝ g t (Pi.single i (1 : ℝ))) = 0

lemma closedAlong_mono {n m : ℕ} {X Y : Set (HSpace n)} {ω : AmbientForm (HSpace n) m}
    (hXY : X ⊆ Y) (h : ClosedAlong Y ω) : ClosedAlong X ω :=
  fun g hg hgX t ht => h g hg (fun u hu => hXY (hgX u hu)) t ht

/-- Stokes for forms closed along `X`: zero period on the boundary of every smooth chain in `X`. -/
theorem period_boundary_eq_zero_of_closedAlong {n m : ℕ} {X : Set (HSpace n)}
    {ω : AmbientForm (HSpace n) m} (hω : ∀ r : ℕ, ContDiff ℝ r ω) (hωX : ClosedAlong X ω)
    {b : Chain (m + 1) (HSpace n)} (hbX : ChainIn X b) (hbS : IsSmoothChain b) :
    period ω (boundary m b) = 0 := by
  have hsingle : ∀ s : Simplex (m + 1) (HSpace n), (∀ t, s t ∈ X) → IsSmoothSimplex s →
      period ω (boundary m (Finsupp.single s 1)) = 0 := by
    intro s hsX hsS
    rw [stokes_simplex ω hω hsS]
    let g := simplexExtension s
    have hg_eq : g = Classical.choose hsS := by simp [g, simplexExtension, hsS]
    have hspec := Classical.choose_spec hsS
    have hg_diff : Differentiable ℝ g := by
      rw [hg_eq]; exact (hspec.1 1).differentiable one_ne_zero
    have hgX : ∀ t ∈ S_wp_hodge_conjecture.stdSimplex (m + 1), g t ∈ X := by
      intro t ht
      have h1 : g t = s (toBary t ht) := by
        rw [hg_eq]; simpa [toBary_succ] using hspec.2 (toBary t ht)
      rw [h1]
      exact hsX _
    have hfront : volume (S_wp_hodge_conjecture.stdSimplex (m + 1) \
        interior (S_wp_hodge_conjecture.stdSimplex (m + 1))) = 0 := by
      refine measure_mono_null ?_ ((convex_stdSimplex (m + 1)).addHaar_frontier volume)
      intro t ht
      exact ⟨subset_closure ht.1, ht.2⟩
    have hae : S_wp_hodge_conjecture.stdSimplex (m + 1) =ᵐ[volume]
        interior (S_wp_hodge_conjecture.stdSimplex (m + 1)) := by
      rw [MeasureTheory.ae_eq_set]
      refine ⟨hfront, ?_⟩
      rw [Set.sdiff_eq_empty.mpr interior_subset, measure_empty]
    rw [setIntegral_congr_set hae]
    exact setIntegral_eq_zero_of_forall_eq_zero fun t ht => hωX g hg_diff hgX t ht
  have hsum_b : b = ∑ s ∈ b.support, (b s) • Finsupp.single s (1 : ℚ) := by
    conv_lhs => rw [← Finsupp.sum_single b]
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp [Finsupp.smul_single]
  rw [hsum_b, map_sum, pn_period_sum]
  refine Finset.sum_eq_zero fun s hs => ?_
  have hne : b s ≠ 0 := Finsupp.mem_support_iff.mp hs
  rw [map_smul, period_smul, hsingle s (hbX s hne) (hbS s hne), mul_zero]

/-- Smoothly homologous chains in `X` have equal periods against forms closed along `X`. -/
theorem period_eq_of_homologous_of_closedAlong {n m : ℕ} {X : Set (HSpace n)}
    {ω : AmbientForm (HSpace n) m} (hω : ∀ r : ℕ, ContDiff ℝ r ω) (hωX : ClosedAlong X ω)
    {c₁ c₂ : Chain m (HSpace n)} {b : Chain (m + 1) (HSpace n)} (hbX : ChainIn X b)
    (hbS : IsSmoothChain b) (hdiff : boundary m b = c₁ - c₂) : period ω c₁ = period ω c₂ := by
  have h := period_boundary_eq_zero_of_closedAlong hω hωX hbX hbS
  rw [hdiff, period_sub] at h
  exact sub_eq_zero.mp h

/-- Continuous version on a smooth projective `X`: the bounding chain may be any continuous chain
in `X` whose boundary is smooth. -/
theorem period_boundary_eq_zero_continuous_of_closedAlong {n d m : ℕ} {X : Set (HSpace n)}
    (hX : SmoothProj n d X) {ω : AmbientForm (HSpace n) m} (hω : ∀ r : ℕ, ContDiff ℝ r ω)
    (hωX : ClosedAlong X ω) {b : Chain (m + 1) (HSpace n)} (hbX : ChainIn X b)
    (hbd : IsSmoothChain (boundary m b)) : period ω (boundary m b) = 0 := by
  obtain ⟨b', hb'X, hb'S, hb'⟩ := smoothing_rel_boundary hX b hbX hbd
  rw [← hb']
  exact period_boundary_eq_zero_of_closedAlong hω hωX hb'X hb'S

/-- Continuous homology invariance of periods of forms closed along a smooth projective `X`. -/
theorem period_eq_of_homologous_continuous_of_closedAlong {n d m : ℕ} {X : Set (HSpace n)}
    (hX : SmoothProj n d X) {ω : AmbientForm (HSpace n) m} (hω : ∀ r : ℕ, ContDiff ℝ r ω)
    (hωX : ClosedAlong X ω) {c₁ c₂ : Chain m (HSpace n)} (hc₁ : IsSmoothChain c₁)
    (hc₂ : IsSmoothChain c₂) {b : Chain (m + 1) (HSpace n)} (hbX : ChainIn X b)
    (hdiff : boundary m b = c₁ - c₂) : period ω c₁ = period ω c₂ := by
  have hbd : IsSmoothChain (boundary m b) := by rw [hdiff]; exact isSmoothChain_sub hc₁ hc₂
  have h := period_boundary_eq_zero_continuous_of_closedAlong hX hω hωX hbX hbd
  rw [hdiff, period_sub] at h
  exact sub_eq_zero.mp h

/-- The Bridge's off-diagonal test forms are closed along `X`. -/
theorem closedAlong_of_offDiagonalTest {n d k : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X)
    {ω : AmbientForm (HSpace n) (2 * k)} (hω : OffDiagonalTest X d k ω) : ClosedAlong X ω := by
  intro g hg hgX t ht
  obtain ⟨U, chartG, u₀, hHol, hu₀, hfu₀, htan⟩ := tangent_in_chart_range hX hg ht hgX
  choose w hw using fun i : Fin (2 * k + 1) => htan (Pi.single i (1 : ℝ))
  rcases hω with ⟨_, a, b', _, _, htest⟩
  have hclosed := (htest U chartG hHol u₀ hu₀).1 w
  have hfun : (fun i : Fin (2 * k + 1) => fderiv ℝ g t (Pi.single i (1 : ℝ))) =
      (fun i => fderiv ℝ (fun r => projPt (chartG r)) u₀ (w i)) := funext hw
  rw [← hfu₀, hfun]
  exact hclosed

/-- The Fubini-Study form is closed along every subset of `Pn n`. -/
theorem pnFS_closedAlong {n : ℕ} {X : Set (HSpace n)} (hX : X ⊆ Pn n) : ClosedAlong X (pnFS n) := by
  intro g hg hgX t ht
  have hev : ∀ᶠ x in nhds t, g x ∈ Pn n :=
    Filter.eventually_of_mem (isOpen_interior.mem_nhds ht) fun x hx => hX (hgX x (interior_subset hx))
  exact pn_extDeriv_FS_eq_zero (pn_idem (hX (hgX t (interior_subset ht)))) _
    fun i => pn_tangent_offdiag (hg t) hev _

/-- Degree-2 de Rham injectivity on `CP^(n+1)` in closed-along form: a smooth 2-cycle bounds a
smooth 3-chain in `Pn (n + 1)` if and only if its period vanishes against every smooth form
closed along `Pn (n + 1)`, if and only if its Fubini-Study period vanishes. -/
theorem pn_deg2_bounds_iff {n : ℕ} {c : Chain 2 (HSpace (n + 1))} (hcX : ChainIn (Pn (n + 1)) c)
    (hcS : IsSmoothChain c) (hcC : boundary 1 c = 0) :
    ((∃ b : Chain 3 (HSpace (n + 1)), ChainIn (Pn (n + 1)) b ∧ IsSmoothChain b ∧
        boundary 2 b = c) ↔
      ∀ ω : AmbientForm (HSpace (n + 1)) 2, (∀ r : ℕ, ContDiff ℝ r ω) →
        ClosedAlong (Pn (n + 1)) ω → period ω c = 0) ∧
    ((∃ b : Chain 3 (HSpace (n + 1)), ChainIn (Pn (n + 1)) b ∧ IsSmoothChain b ∧
        boundary 2 b = c) ↔ period (pnFS (n + 1)) c = 0) := by
  have hfwd : (∃ b : Chain 3 (HSpace (n + 1)), ChainIn (Pn (n + 1)) b ∧ IsSmoothChain b ∧
      boundary 2 b = c) → ∀ ω : AmbientForm (HSpace (n + 1)) 2, (∀ r : ℕ, ContDiff ℝ r ω) →
        ClosedAlong (Pn (n + 1)) ω → period ω c = 0 := by
    rintro ⟨b, hbX, hbS, rfl⟩ ω hω hωX
    exact period_boundary_eq_zero_of_closedAlong hω hωX hbX hbS
  refine ⟨⟨hfwd, fun h => dri_deg2_Pn hcX hcS hcC
      (h _ (pn_contDiff_FS _) (pnFS_closedAlong subset_rfl))⟩,
    ⟨fun hb => hfwd hb _ (pn_contDiff_FS _) (pnFS_closedAlong subset_rfl),
      fun h => dri_deg2_Pn hcX hcS hcC h⟩⟩

end ClosedAlongStokes

/-! ## 4-Torus H_2(T^4) Span Theorem -/

section T4TorusH2

open scoped Topology

/-! ### 1. 4-Torus and Universal Cover -/

/-- The 4-torus `T^4 ⊆ (Fin 4 → ℂ)`. -/
def t4_T4 : Set (Fin 4 → ℂ) :=
  {z | ∀ i : Fin 4, ‖z i‖ = 1}

/-- 1D universal covering map `x ↦ exp (2π i x)`. -/
noncomputable def t4_exp1 : C(ℝ, ℂ) :=
  ⟨fun x => Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I), by
    refine Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp ?_).mul continuous_const)
    exact continuous_const.mul continuous_id⟩

/-- 4D universal covering map `ℝ^4 → T^4`. -/
noncomputable def t4_exp4 : C(Fin 4 → ℝ, Fin 4 → ℂ) :=
  ⟨fun x i => t4_exp1 (x i), by
    refine continuous_pi fun i => t4_exp1.continuous.comp (continuous_apply i)⟩

lemma t4t_exp1_mem (x : ℝ) : ‖t4_exp1 x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

lemma t4_exp4_mem (x : Fin 4 → ℝ) : t4_exp4 x ∈ t4_T4 := fun i =>
  t4t_exp1_mem (x i)

lemma t4t_exp1_contDiff (r : ℕ) : ContDiff ℝ r t4_exp1 := by
  have h1 : ContDiff ℝ r (fun x : ℝ => 2 * Real.pi * x) :=
    contDiff_const.mul contDiff_id
  exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp h1).mul contDiff_const)

lemma t4_exp4_contDiff (r : ℕ) : ContDiff ℝ r t4_exp4 := by
  rw [contDiff_pi]
  intro i
  exact (t4t_exp1_contDiff r).comp (contDiff_apply ℝ ℝ i)

lemma t4t_exp1_add_int (x : ℝ) (m : ℤ) : t4_exp1 (x + m) = t4_exp1 x := by
  change Complex.exp ((2 * Real.pi * (x + m) : ℝ) * Complex.I) =
    Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)
  have hlin : ((2 * Real.pi * (x + m) : ℝ) : ℂ) * Complex.I =
      ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I + (m : ℤ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [hlin, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma t4_exp4_add_int (x : Fin 4 → ℝ) (m : Fin 4 → ℤ) :
    t4_exp4 (fun i => x i + m i) = t4_exp4 x := by
  funext i
  exact t4t_exp1_add_int (x i) (m i)

lemma t4t_exp1_eq_iff (x y : ℝ) : t4_exp1 x = t4_exp1 y ↔ ∃ m : ℤ, x - y = m := by
  constructor
  · intro h
    change Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I) =
      Complex.exp ((2 * Real.pi * y : ℝ) * Complex.I) at h
    rw [Complex.exp_eq_exp_iff_exists_int] at h
    obtain ⟨m, hm⟩ := h
    refine ⟨m, ?_⟩
    have hre := congrArg Complex.re (congrArg (· * (-Complex.I)) hm)
    simp only [mul_assoc, add_mul] at hre
    have hpi : 0 < 2 * Real.pi := by positivity
    have h1 : 2 * Real.pi * x = 2 * Real.pi * y + (m : ℝ) * (2 * Real.pi) := by
      simpa [Complex.ofReal_re, Complex.intCast_re, mul_comm, mul_assoc] using hre
    nlinarith
  · rintro ⟨m, hm⟩
    have hxy : x = y + m := by linarith
    rw [hxy]
    exact t4t_exp1_add_int y m

lemma t4t_exp4_eq_iff (x y : Fin 4 → ℝ) :
    t4_exp4 x = t4_exp4 y ↔ ∃ m : Fin 4 → ℤ, ∀ i, x i - y i = m i := by
  constructor
  · intro h
    have hi : ∀ i : Fin 4, ∃ m : ℤ, x i - y i = m := fun i =>
      (t4t_exp1_eq_iff (x i) (y i)).mp (congrFun h i)
    exact ⟨fun i => Classical.choose (hi i), fun i => Classical.choose_spec (hi i)⟩
  · rintro ⟨m, hm⟩
    have hxy : x = fun i => y i + m i := by
      funext i
      linarith [hm i]
    rw [hxy]
    exact t4_exp4_add_int y m

/-! ### 2. Affine Simplices in R^4 and Standard 2-Tori -/

/-- Affine `k`-simplex in `Fin 4 → ℝ` spanned by vertices `v : Fin (k + 1) → (Fin 4 → ℝ)`. -/
noncomputable def t4_affSimplex {k : ℕ} (v : Fin (k + 1) → (Fin 4 → ℝ)) :
    Simplex k (Fin 4 → ℝ) :=
  ⟨fun t => ∑ j : Fin (k + 1), t.val j • v j, by
    refine continuous_finsetSum _ fun j _ => ?_
    exact ((continuous_apply j).comp continuous_subtype_val).smul continuous_const⟩

lemma t4t_affSimplex_apply {k : ℕ} (v : Fin (k + 1) → (Fin 4 → ℝ)) (t : BarySimplex k) :
    t4_affSimplex v t = ∑ j : Fin (k + 1), t.val j • v j := rfl

lemma t4t_affSimplex_vertex {k : ℕ} (v : Fin (k + 1) → (Fin 4 → ℝ)) (j : Fin (k + 1)) :
    t4_affSimplex v (_root_.stdSimplex.vertex j) = v j := by
  rw [t4t_affSimplex_apply]
  change ∑ l : Fin (k + 1), ((Pi.single j (1 : ℝ) : Fin (k + 1) → ℝ) l) • v l = v j
  simp

lemma t4_affSimplex_isSmooth {k : ℕ} (v : Fin (k + 1) → (Fin 4 → ℝ)) :
    IsSmoothSimplex (t4_affSimplex v) := by
  refine ⟨fun u => (1 - ∑ j : Fin k, u j) • v 0 + ∑ j : Fin k, u j • v j.succ, ?_, ?_⟩
  · intro 
    refine ((contDiff_const.sub (ContDiff.sum fun j _ => contDiff_apply ℝ ℝ j)).smul
      contDiff_const).add ?_
    exact ContDiff.sum fun j _ => (contDiff_apply ℝ ℝ j).smul contDiff_const
  · intro t
    have ht := t.property.2
    rw [Fin.sum_univ_succ] at ht
    have h0 : 1 - ∑ j : Fin k, t.val j.succ = t.val 0 := by linarith
    dsimp only
    rw [h0, t4t_affSimplex_apply, Fin.sum_univ_succ]

lemma t4_simplexFace_affSimplex {k : ℕ} (v : Fin (k + 2) → (Fin 4 → ℝ)) (i : Fin (k + 2)) :
    simplexFace (t4_affSimplex v) i = t4_affSimplex (v ∘ i.succAbove) := by
  ext t a
  simp only [simplexFace, ContinuousMap.comp_apply, ContinuousMap.coe_mk, t4t_affSimplex_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hmap : ∀ c : Fin (k + 2),
      (_root_.stdSimplex.map i.succAbove t).val c =
        ∑ j : Fin (k + 1) with i.succAbove j = c, t.val j := fun c => by
    change (FunOnFinite.linearMap ℝ ℝ i.succAbove t.val) c = _
    rw [FunOnFinite.linearMap_apply_apply]
  simp_rw [hmap, Finset.sum_mul]
  have hcongr : ∑ c : Fin (k + 2), ∑ j : Fin (k + 1) with i.succAbove j = c, t.val j * v c a =
      ∑ c : Fin (k + 2), ∑ j : Fin (k + 1) with i.succAbove j = c,
        t.val j * v (i.succAbove j) a := by
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j hj => ?_
    rw [(Finset.mem_filter.mp hj).2]
  rw [hcongr]
  exact Finset.sum_fiberwise Finset.univ i.succAbove
    (fun j => t.val j * v (i.succAbove j) a)

/-- Realize a vertex chain in `Fin 4 → ℝ` as a singular chain. -/
noncomputable def t4_realize {k : ℕ} :
    VChain (Fin 4 → ℝ) k →ₗ[ℚ] Chain k (Fin 4 → ℝ) :=
  Finsupp.lmapDomain ℚ ℚ t4_affSimplex

lemma t4t_realize_single {k : ℕ} (v : Fin (k + 1) → (Fin 4 → ℝ)) (q : ℚ) :
    t4_realize (Finsupp.single v q) = Finsupp.single (t4_affSimplex v) q := by
  simp [t4_realize]

lemma t4t_isSmoothChain_realize {k : ℕ} (c : VChain (Fin 4 → ℝ) k) :
    IsSmoothChain (t4_realize c) := by
  induction c using Finsupp.induction_linear with
  | zero => exact isSmoothChain_zero
  | add a b ha hb => rw [map_add]; exact isSmoothChain_add ha hb
  | single v q => rw [t4t_realize_single]; exact isSmoothChain_single (t4_affSimplex_isSmooth v) q

theorem t4_boundary_realize {k : ℕ} (c : VChain (Fin 4 → ℝ) (k + 1)) :
    boundary k (t4_realize c) = t4_realize (vboundary (Fin 4 → ℝ) k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single v q =>
    rw [t4t_realize_single, single_eq_smul (t4_affSimplex v) q, single_eq_smul v q,
      map_smul, map_smul, map_smul]
    congr 1
    rw [boundary, Finsupp.linearCombination_single, one_smul, vboundary_single, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [t4t_realize_single, t4_simplexFace_affSimplex, one_mul]

/-- Standard 2-torus chain in `ℝ^4` for directions `a, b : Fin 4`. -/
noncomputable def t4_torusR (a b : Fin 4) : Chain 2 (Fin 4 → ℝ) :=
  t4_realize
    (Finsupp.single ![0, Pi.single a (1 : ℝ), Pi.single a (1 : ℝ) + Pi.single b (1 : ℝ)] 1 -
      Finsupp.single ![0, Pi.single b (1 : ℝ), Pi.single a (1 : ℝ) + Pi.single b (1 : ℝ)] 1)

/-- Standard 2-torus cycle in `T^4` for directions `a, b : Fin 4`. -/
noncomputable def t4_torusCycle (a b : Fin 4) : Chain 2 (Fin 4 → ℂ) :=
  pushChain t4_exp4 (t4_torusR a b)

theorem t4_torusCycle_chainIn (a b : Fin 4) : ChainIn t4_T4 (t4_torusCycle a b) :=
  chainIn_pushChain t4_exp4 (fun x _ => t4_exp4_mem x) (fun _ _ _ => Set.mem_univ _)

theorem t4_torusCycle_isSmoothChain (a b : Fin 4) : IsSmoothChain (t4_torusCycle a b) :=
  isSmoothChain_pushChain t4_exp4_contDiff (t4t_isSmoothChain_realize _)

lemma t4t_exp4_affSimplex_add_int {k : ℕ} (v : Fin (k + 1) → (Fin 4 → ℝ)) (m : Fin 4 → ℤ) :
    pushSimplex t4_exp4 (t4_affSimplex (fun j i => v j i + m i)) =
      pushSimplex t4_exp4 (t4_affSimplex v) := by
  ext t i
  simp only [pushSimplex, ContinuousMap.comp_apply, t4_exp4, ContinuousMap.coe_mk,
    t4t_affSimplex_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hsum : (∑ j : Fin (k + 1), t.val j * (v j i + m i)) =
      (∑ j : Fin (k + 1), t.val j * v j i) + (m i : ℝ) := by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, t.property.2, one_mul]
  rw [hsum]
  exact t4t_exp1_add_int _ (m i)

theorem t4_torusCycle_isCycle (a b : Fin 4) : boundary 1 (t4_torusCycle a b) = 0 := by
  unfold t4_torusCycle t4_torusR
  rw [boundary_pushChain, t4_boundary_realize, map_sub, vboundary_single, vboundary_single]
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_one, pow_one, mul_neg, Fin.val_two]
  norm_num only
  simp only [Finsupp.single_neg, map_add, map_sub, map_neg, pushChain_single, t4t_realize_single]
  have h0a : pushSimplex t4_exp4
      (t4_affSimplex (![0, (Pi.single a (1 : ℝ) : Fin 4 → ℝ),
        (Pi.single a (1 : ℝ) : Fin 4 → ℝ) + (Pi.single b (1 : ℝ) : Fin 4 → ℝ)] ∘
        (0 : Fin 3).succAbove)) =
      pushSimplex t4_exp4
        (t4_affSimplex (![0, (Pi.single b (1 : ℝ) : Fin 4 → ℝ),
          (Pi.single a (1 : ℝ) : Fin 4 → ℝ) + (Pi.single b (1 : ℝ) : Fin 4 → ℝ)] ∘
          (2 : Fin 3).succAbove)) := by
    have h1 : (![0, (Pi.single a (1 : ℝ) : Fin 4 → ℝ),
        (Pi.single a (1 : ℝ) : Fin 4 → ℝ) + (Pi.single b (1 : ℝ) : Fin 4 → ℝ)] ∘
        (0 : Fin 3).succAbove) =
        fun j i => (![0, (Pi.single b (1 : ℝ) : Fin 4 → ℝ),
          (Pi.single a (1 : ℝ) : Fin 4 → ℝ) + (Pi.single b (1 : ℝ) : Fin 4 → ℝ)] ∘
          (2 : Fin 3).succAbove) j i + ((Pi.single a (1 : ℤ) : Fin 4 → ℤ) i : ℝ) := by
      funext j i
      fin_cases j
      · simp [Fin.succAbove, Pi.single_apply]
      · simp [Fin.succAbove, Pi.single_apply]
        ring
    rw [h1]
    exact t4t_exp4_affSimplex_add_int _ _
  have h0b : pushSimplex t4_exp4
      (t4_affSimplex (![0, (Pi.single b (1 : ℝ) : Fin 4 → ℝ),
        (Pi.single a (1 : ℝ) : Fin 4 → ℝ) + (Pi.single b (1 : ℝ) : Fin 4 → ℝ)] ∘
        (0 : Fin 3).succAbove)) =
      pushSimplex t4_exp4
        (t4_affSimplex (![0, (Pi.single a (1 : ℝ) : Fin 4 → ℝ),
          (Pi.single a (1 : ℝ) : Fin 4 → ℝ) + (Pi.single b (1 : ℝ) : Fin 4 → ℝ)] ∘
          (2 : Fin 3).succAbove)) := by
    have h1 : (![0, (Pi.single b (1 : ℝ) : Fin 4 → ℝ),
        (Pi.single a (1 : ℝ) : Fin 4 → ℝ) + (Pi.single b (1 : ℝ) : Fin 4 → ℝ)] ∘
        (0 : Fin 3).succAbove) =
        fun j i => (![0, (Pi.single a (1 : ℝ) : Fin 4 → ℝ),
          (Pi.single a (1 : ℝ) : Fin 4 → ℝ) + (Pi.single b (1 : ℝ) : Fin 4 → ℝ)] ∘
          (2 : Fin 3).succAbove) j i + ((Pi.single b (1 : ℤ) : Fin 4 → ℤ) i : ℝ) := by
      funext j i
      fin_cases j
      · simp [Fin.succAbove, Pi.single_apply]
      · simp [Fin.succAbove, Pi.single_apply]
    rw [h1]
    exact t4t_exp4_affSimplex_add_int _ _
  have hmid : (![0, (Pi.single a (1 : ℝ) : Fin 4 → ℝ),
      (Pi.single a (1 : ℝ) : Fin 4 → ℝ) + (Pi.single b (1 : ℝ) : Fin 4 → ℝ)] ∘
      (1 : Fin 3).succAbove) =
      (![0, (Pi.single b (1 : ℝ) : Fin 4 → ℝ),
        (Pi.single a (1 : ℝ) : Fin 4 → ℝ) + (Pi.single b (1 : ℝ) : Fin 4 → ℝ)] ∘
        (1 : Fin 3).succAbove) := by
    funext j
    fin_cases j <;> simp [Fin.succAbove]
  rw [h0a, h0b, hmid]
  abel

/-! ### 3. Smooth Simplex Angle Lift and Homotopy to Affine Chains -/

lemma t4t_hasFDerivAt_intervalIntegral {k : ℕ} (F : ℝ × Param k → ℝ)
    (hF : ∀ m : ℕ, ContDiff ℝ m F) (u₀ : Param k) :
    HasFDerivAt (fun u : Param k => ∫ x in (0 : ℝ)..1, F (x, u))
      (∫ x in (0 : ℝ)..1, (fderiv ℝ F (x, u₀)).comp (ContinuousLinearMap.inr ℝ ℝ (Param k))) u₀ := by
  let dF : Param k → ℝ → Param k →L[ℝ] ℝ := fun u x =>
    (fderiv ℝ F (x, u)).comp (ContinuousLinearMap.inr ℝ ℝ (Param k))
  have hfd_cont : Continuous (fderiv ℝ F) :=
    ((hF 1).fderiv_right (m := (0 : ℕ)) (by simp)).continuous
  have hdF_cont : Continuous (fun p : ℝ × Param k => dF p.2 p.1) :=
    hfd_cont.clm_comp continuous_const
  let K : Set (ℝ × Param k) := Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall u₀ 1
  have hK_cp : IsCompact K := isCompact_Icc.prod (isCompact_closedBall u₀ 1)
  have hK_ne : K.Nonempty := ⟨(0, u₀), ⟨le_rfl, zero_le_one⟩, Metric.mem_closedBall_self zero_le_one⟩
  obtain ⟨pM, _, hpM⟩ := hK_cp.exists_isMaxOn hK_ne hdF_cont.norm.continuousOn
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ p ∈ K, ‖dF p.2 p.1‖ ≤ M := ⟨_, fun p hp => hpM hp⟩
  have hF_meas : ∀ᶠ u in 𝓝 u₀, AEStronglyMeasurable (fun x => F (x, u))
      (volume.restrict (Set.uIoc 0 1)) :=
    Filter.Eventually.of_forall fun u =>
      ((hF 0).continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  have hF_int : IntervalIntegrable (fun x => F (x, u₀)) volume 0 1 :=
    ((hF 0).continuous.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 1
  have hdF_meas : AEStronglyMeasurable (fun x => dF u₀ x) (volume.restrict (Set.uIoc 0 1)) :=
    (hdF_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  have h_bound : ∀ᵐ x ∂volume.restrict (Set.uIoc 0 1),
      ∀ u ∈ Metric.closedBall u₀ 1, ‖dF u x‖ ≤ M := by
    rw [ae_restrict_iff' measurableSet_uIoc]
    refine ae_of_all _ fun x hx u hu => ?_
    have hx01 : x ∈ Set.Icc (0 : ℝ) 1 := by
      rw [Set.uIoc_of_le zero_le_one] at hx
      exact ⟨hx.1.le, hx.2⟩
    exact hM (x, u) (Set.mk_mem_prod hx01 hu)
  have h_diff : ∀ᵐ x ∂volume.restrict (Set.uIoc 0 1),
      ∀ u ∈ Metric.closedBall u₀ 1, HasFDerivAt (fun u' => F (x, u')) (dF u x) u := by
    refine ae_of_all _ fun x u _ => ?_
    have hFd : HasFDerivAt F (fderiv ℝ F (x, u)) (x, u) :=
      ((hF 1).differentiable one_ne_zero (x, u)).hasFDerivAt
    have hin : HasFDerivAt (fun u' : Param k => (x, u'))
        (ContinuousLinearMap.inr ℝ ℝ (Param k)) u :=
      (hasFDerivAt_const x u).prodMk (hasFDerivAt_id u)
    exact hFd.comp u hin
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le''
    (F := fun u x => F (x, u)) (F' := dF)
    (Metric.closedBall_mem_nhds u₀ zero_lt_one) hF_meas hF_int hdF_meas h_bound
    intervalIntegrable_const h_diff

lemma t4t_contDiff_intervalIntegral :
    ∀ (r : ℕ) {k : ℕ} (F : ℝ × Param k → ℝ), (∀ m : ℕ, ContDiff ℝ m F) →
      ContDiff ℝ r (fun u : Param k => ∫ x in (0 : ℝ)..1, F (x, u))
  | 0, k, F, hF => by
    simp only [Nat.cast_zero, contDiff_zero]
    have hunc : Continuous (Function.uncurry (fun (u : Param k) (x : ℝ) => F (x, u))) :=
      (hF 0).continuous.comp (continuous_snd.prodMk continuous_fst)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hunc 0 1
  | r + 1, k, F, hF => by
    rw [show ((r + 1 : ℕ) : WithTop ℕ∞) = (r : WithTop ℕ∞) + 1 from rfl,
      contDiff_succ_iff_fderiv_apply]
    have hfd_cont : Continuous (fderiv ℝ F) :=
      ((hF 1).fderiv_right (m := (0 : ℕ)) (by simp)).continuous
    have hdF_cont : Continuous (fun p : ℝ × Param k =>
        (fderiv ℝ F p).comp (ContinuousLinearMap.inr ℝ ℝ (Param k))) :=
      hfd_cont.clm_comp continuous_const
    refine ⟨fun u => (t4t_hasFDerivAt_intervalIntegral F hF u).differentiableAt,
      fun h => by simp at h, fun w => ?_⟩
    have heq : (fun u : Param k => fderiv ℝ (fun u' => ∫ x in (0 : ℝ)..1, F (x, u')) u w) =
        fun u => ∫ x in (0 : ℝ)..1, fderiv ℝ F (x, u) ((0 : ℝ), w) := by
      funext u
      rw [(t4t_hasFDerivAt_intervalIntegral F hF u).fderiv]
      have hint : IntervalIntegrable (fun x =>
          (fderiv ℝ F (x, u)).comp (ContinuousLinearMap.inr ℝ ℝ (Param k))) volume 0 1 :=
        (hdF_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 1
      have hL := (ContinuousLinearMap.apply ℝ ℝ w).intervalIntegral_comp_comm hint
      simpa using hL.symm
    rw [heq]
    refine t4t_contDiff_intervalIntegral r (fun p : ℝ × Param k => fderiv ℝ F p ((0 : ℝ), w)) ?_
    intro m
    exact ((hF (m + 1)).fderiv_right (m := (m : ℕ)) (by simp)).clm_apply contDiff_const

lemma t4t_angle_lift_1d {γ : ℝ → ℂ} (hγ_cd : ∀ r : ℕ, ContDiff ℝ r γ)
    (hγ_norm : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ‖γ τ‖ = 1) :
    Complex.exp (((Complex.arg (γ 0) +
      ∫ x in (0 : ℝ)..1, (deriv γ x * star (γ x)).im /
        p1_posClamp (1 / 2) (Complex.normSq (γ x))) : ℝ) * Complex.I) = γ 1 := by
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  let integrand : ℝ → ℝ := fun x =>
    (deriv γ x * star (γ x)).im / p1_posClamp (1 / 2) (Complex.normSq (γ x))
  have hint_cd : ∀ r : ℕ, ContDiff ℝ r integrand := fun r => by
    have hd : ContDiff ℝ r (deriv γ) := (hγ_cd (r + 1)).deriv'
    have hst : ContDiff ℝ r (fun x => star (γ x)) := Complex.conjCLE.contDiff.comp (hγ_cd r)
    have hnum : ContDiff ℝ r (fun x => (deriv γ x * star (γ x)).im) :=
      Complex.imCLM.contDiff.comp (hd.mul hst)
    have hden : ContDiff ℝ r (fun x => p1_posClamp (1 / 2) (Complex.normSq (γ x))) :=
      (p1_contDiff_posClamp hhalf r).comp ((p1a_contDiff_normSq r).comp (hγ_cd r))
    have hne : ∀ x, p1_posClamp (1 / 2) (Complex.normSq (γ x)) ≠ 0 := fun x =>
      (lt_of_lt_of_le (by norm_num) (p1_posClamp_pos hhalf _)).ne'
    exact hnum.div hden hne
  have hint_cont : Continuous integrand := (hint_cd 0).continuous
  let θ : ℝ → ℝ := fun u => Complex.arg (γ 0) + ∫ x in (0 : ℝ)..u, integrand x
  have hθ_hasDeriv : ∀ u : ℝ, HasDerivAt θ (integrand u) u := fun u => by
    have h := intervalIntegral.integral_hasDerivAt_right
      (hint_cont.intervalIntegrable 0 u) (hint_cont.stronglyMeasurableAtFilter _ _)
      hint_cont.continuousAt
    simpa [θ] using h.const_add (Complex.arg (γ 0))
  let φ : ℝ → ℂ := fun u => γ u * Complex.exp (-((θ u : ℂ) * Complex.I))
  have hφ_zero : φ 0 = 1 := by
    have hθ0 : θ 0 = Complex.arg (γ 0) := by simp [θ]
    have hn0 : ‖γ 0‖ = 1 := hγ_norm 0 ⟨le_rfl, zero_le_one⟩
    have hexp0 : Complex.exp ((θ 0 : ℂ) * Complex.I) = γ 0 := by
      rw [hθ0]
      have h := Complex.norm_mul_exp_arg_mul_I (γ 0)
      rw [hn0] at h
      simpa using h
    dsimp only [φ]
    conv_lhs => rw [← hexp0]
    rw [← Complex.exp_add]
    simp
  have hφ_deriv : ∀ u ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ 0 u := fun u hu => by
    have hN_const : EqOn (fun x : ℝ => Complex.normSq (γ x)) (fun _ => (1 : ℝ)) (Set.Icc 0 1) := by
      intro x hx
      dsimp only
      rw [Complex.normSq_eq_norm_sq, hγ_norm x hx, one_pow]
    have hγ_d : HasDerivAt γ (deriv γ u) u := ((hγ_cd 1).differentiable one_ne_zero u).hasDerivAt
    have hre_d : HasDerivAt (fun x => (γ x).re) (deriv γ u).re u :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt u hγ_d
    have him_d : HasDerivAt (fun x => (γ x).im) (deriv γ u).im u :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt u hγ_d
    have hns_d : HasDerivWithinAt (fun x => Complex.normSq (γ x))
        ((deriv γ u).re * (γ u).re + (γ u).re * (deriv γ u).re +
          ((deriv γ u).im * (γ u).im + (γ u).im * (deriv γ u).im)) (Set.Icc 0 1) u := by
      have hsq := (hre_d.mul hre_d).add (him_d.mul him_d)
      have hns_eq : (fun x => Complex.normSq (γ x)) =
          fun x => (γ x).re * (γ x).re + (γ x).im * (γ x).im := by
        funext x; simp [Complex.normSq_apply]
      rw [hns_eq]
      exact hsq.hasDerivWithinAt
    have h1_d : HasDerivWithinAt (fun _ : ℝ => (1 : ℝ)) 0 (Set.Icc 0 1) u :=
      hasDerivWithinAt_const u (Set.Icc 0 1) (1 : ℝ)
    have hre_zero_sum : (deriv γ u).re * (γ u).re + (γ u).re * (deriv γ u).re +
        ((deriv γ u).im * (γ u).im + (γ u).im * (deriv γ u).im) = 0 := by
      have hd1 := hns_d.derivWithin (uniqueDiffOn_Icc zero_lt_one u hu)
      have hd2 := h1_d.derivWithin (uniqueDiffOn_Icc zero_lt_one u hu)
      have hdw : derivWithin (fun x => Complex.normSq (γ x)) (Set.Icc 0 1) u =
          derivWithin (fun _ : ℝ => (1 : ℝ)) (Set.Icc 0 1) u :=
        derivWithin_congr hN_const (hN_const hu)
      rw [← hd1, hdw, hd2]
    have hre_zero : (deriv γ u * star (γ u)).re = 0 := by
      simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, mul_neg,
        sub_neg_eq_add]
      linarith
    have hns1 : Complex.normSq (γ u) = 1 := hN_const hu
    have hint_u : integrand u = (deriv γ u * star (γ u)).im := by
      dsimp only [integrand]
      rw [hns1, p1_posClamp_eq hhalf 1 (by norm_num), div_one]
    have hprod_eq : deriv γ u * star (γ u) = (integrand u : ℂ) * Complex.I := by
      apply Complex.ext
      · rw [hre_zero]; simp
      · rw [hint_u]; simp
    have hstar_mul : star (γ u) * γ u = 1 := by
      apply Complex.ext
      · simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, neg_mul,
          sub_neg_eq_add, Complex.one_re]
        simpa [Complex.normSq_apply, mul_comm] using hns1
      · simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im, neg_mul,
          Complex.one_im]
        ring
    have hderiv_γ_u : deriv γ u = γ u * ((integrand u : ℂ) * Complex.I) := by
      calc
        deriv γ u = deriv γ u * (1 : ℂ) := (mul_one _).symm
        _ = deriv γ u * (star (γ u) * γ u) := by rw [hstar_mul]
        _ = (deriv γ u * star (γ u)) * γ u := (mul_assoc _ _ _).symm
        _ = ((integrand u : ℂ) * Complex.I) * γ u := by rw [hprod_eq]
        _ = γ u * ((integrand u : ℂ) * Complex.I) := mul_comm _ _
    have hexp_d : HasDerivAt (fun x => Complex.exp (-((θ x : ℂ) * Complex.I)))
        (Complex.exp (-((θ u : ℂ) * Complex.I)) * (-((integrand u : ℂ) * Complex.I))) u := by
      have h1 : HasDerivAt (fun x => -((θ x : ℂ) * Complex.I)) (-((integrand u : ℂ) * Complex.I)) u :=
        ((hθ_hasDeriv u).ofReal_comp.mul_const Complex.I).neg
      exact h1.cexp
    have hmul_d : HasDerivAt φ
        (deriv γ u * Complex.exp (-((θ u : ℂ) * Complex.I)) +
          γ u * (Complex.exp (-((θ u : ℂ) * Complex.I)) * (-((integrand u : ℂ) * Complex.I)))) u :=
      hγ_d.mul hexp_d
    convert hmul_d using 1
    rw [hderiv_γ_u]
    ring
  have hφ_diff : DifferentiableOn ℝ φ (Set.Icc 0 1) := fun u hu =>
    (hφ_deriv u hu).differentiableAt.differentiableWithinAt
  have hφ_fderiv : ∀ u ∈ Set.Icc (0 : ℝ) 1, fderivWithin ℝ φ (Set.Icc 0 1) u = 0 := fun u hu => by
    rw [(hφ_deriv u hu).differentiableAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one u hu),
      (hφ_deriv u hu).hasFDerivAt.fderiv]
    simp
  have hφ_eq_one : φ 1 = 1 := by
    have h := (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero hφ_diff hφ_fderiv
      ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
    exact h.trans hφ_zero
  calc
    Complex.exp (((θ 1 : ℝ) : ℂ) * Complex.I)
        = 1 * Complex.exp ((θ 1 : ℂ) * Complex.I) := (one_mul _).symm
    _ = φ 1 * Complex.exp ((θ 1 : ℂ) * Complex.I) := by rw [hφ_eq_one]
    _ = γ 1 * (Complex.exp (-((θ 1 : ℂ) * Complex.I)) * Complex.exp ((θ 1 : ℂ) * Complex.I)) :=
          mul_assoc _ _ _
    _ = γ 1 := by rw [← Complex.exp_add]; simp

lemma t4t_angle_lift_simplex1 {k : ℕ} {s : Simplex k ℂ} (hsS : IsSmoothSimplex s)
    (hs1 : ∀ t, ‖s t‖ = 1) :
    ∃ φ : Param k → ℝ, (∀ r : ℕ, ContDiff ℝ r φ) ∧
      ∀ t : BarySimplex k, t4_exp1 (φ (fun i => t.val i.succ)) = s t := by
  obtain ⟨g, hg, hgs⟩ := hsS
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  let F : ℝ × Param k → ℝ := fun p =>
    (fderiv ℝ g (p.1 • p.2) p.2 * star (g (p.1 • p.2))).im /
      p1_posClamp (1 / 2) (Complex.normSq (g (p.1 • p.2)))
  have hF_cd : ∀ m : ℕ, ContDiff ℝ m F := fun m => by
    have hsm : ContDiff ℝ m (fun p : ℝ × Param k => p.1 • p.2) :=
      contDiff_fst.smul contDiff_snd
    have hfd : ContDiff ℝ m (fun p : ℝ × Param k => fderiv ℝ g (p.1 • p.2) p.2) :=
      (((hg (m + 1)).fderiv_right (m := (m : ℕ)) (by simp)).comp hsm).clm_apply contDiff_snd
    have hst : ContDiff ℝ m (fun p : ℝ × Param k => star (g (p.1 • p.2))) :=
      Complex.conjCLE.contDiff.comp ((hg m).comp hsm)
    have hnum : ContDiff ℝ m (fun p : ℝ × Param k =>
        (fderiv ℝ g (p.1 • p.2) p.2 * star (g (p.1 • p.2))).im) :=
      Complex.imCLM.contDiff.comp (hfd.mul hst)
    have hden : ContDiff ℝ m (fun p : ℝ × Param k =>
        p1_posClamp (1 / 2) (Complex.normSq (g (p.1 • p.2)))) :=
      (p1_contDiff_posClamp hhalf m).comp ((p1a_contDiff_normSq m).comp ((hg m).comp hsm))
    have hne : ∀ p : ℝ × Param k,
        p1_posClamp (1 / 2) (Complex.normSq (g (p.1 • p.2))) ≠ 0 := fun p =>
      (lt_of_lt_of_le (by norm_num) (p1_posClamp_pos hhalf _)).ne'
    exact hnum.div hden hne
  let φ : Param k → ℝ := fun u => (Complex.arg (g 0) + ∫ x in (0 : ℝ)..1, F (x, u)) / (2 * Real.pi)
  refine ⟨φ, ?_, ?_⟩
  · intro r
    exact (contDiff_const.add (t4t_contDiff_intervalIntegral r F hF_cd)).div_const (2 * Real.pi)
  · intro t
    let u : Param k := fun i => t.val i.succ
    have hu : u ∈ stdSimplex k := bary_mem_stdSimplex t
    let γ : ℝ → ℂ := fun τ => g (τ • u)
    have hγ_cd : ∀ r : ℕ, ContDiff ℝ r γ := fun r =>
      (hg r).comp (contDiff_id.smul contDiff_const)
    have hγ_norm : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ‖γ τ‖ = 1 := by
      intro τ hτ
      have hτu : τ • u ∈ stdSimplex k := by
        refine ⟨fun i => mul_nonneg hτ.1 (hu.1 i), ?_⟩
        simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
        exact mul_le_one₀ hτ.2 (Finset.sum_nonneg fun i _ => hu.1 i) hu.2
      have hgb := hgs (toBary (τ • u) hτu)
      rw [toBary_succ] at hgb
      change ‖g (τ • u)‖ = 1
      rw [hgb]
      exact hs1 _
    have hderiv : ∀ x : ℝ, deriv γ x = fderiv ℝ g (x • u) u := fun x => by
      have h1 : HasDerivAt (fun τ : ℝ => τ • u) u x := by
        simpa using (hasDerivAt_id x).smul_const u
      have h2 : HasFDerivAt g (fderiv ℝ g (x • u)) (x • u) :=
        ((hg 1).differentiable one_ne_zero (x • u)).hasFDerivAt
      exact (h2.comp_hasDerivAt x h1).deriv
    have hint_eq : ∀ x : ℝ, (deriv γ x * star (γ x)).im /
        p1_posClamp (1 / 2) (Complex.normSq (γ x)) = F (x, u) := fun x => by
      simp only [F, γ, hderiv]
    have hlift := t4t_angle_lift_1d hγ_cd hγ_norm
    simp_rw [hint_eq] at hlift
    have h2pi : 2 * Real.pi * φ u = Complex.arg (γ 0) + ∫ x in (0 : ℝ)..1, F (x, u) := by
      dsimp only [φ, γ]
      rw [zero_smul]
      have hpi : 2 * Real.pi ≠ 0 := by positivity
      field_simp
    change Complex.exp ((2 * Real.pi * φ u : ℝ) * Complex.I) = s t
    rw [h2pi, hlift]
    dsimp only [γ]
    rw [one_smul]
    exact hgs t

lemma t4t_lift_simplex4 {k : ℕ} {s : Simplex k (Fin 4 → ℂ)} (hsS : IsSmoothSimplex s)
    (hsT : ∀ t, s t ∈ t4_T4) :
    ∃ φ : Param k → (Fin 4 → ℝ), (∀ r : ℕ, ContDiff ℝ r φ) ∧
      ∀ t : BarySimplex k, t4_exp4 (φ (fun i => t.val i.succ)) = s t := by
  obtain ⟨g, hg, hgs⟩ := hsS
  have hcoord : ∀ i : Fin 4, ∃ φi : Param k → ℝ, (∀ r : ℕ, ContDiff ℝ r φi) ∧
      ∀ t : BarySimplex k, t4_exp1 (φi (fun j => t.val j.succ)) = s t i := by
    intro i
    let si : Simplex k ℂ := ⟨fun t => s t i, (continuous_apply i).comp s.continuous⟩
    have hsiS : IsSmoothSimplex si :=
      ⟨fun u => g u i, fun r => (contDiff_apply ℝ ℂ i).comp (hg r), fun t => congrFun (hgs t) i⟩
    have hsi1 : ∀ t, ‖si t‖ = 1 := fun t => hsT t i
    exact t4t_angle_lift_simplex1 hsiS hsi1
  choose φ hφ_cd hφ_eq using hcoord
  refine ⟨fun u i => φ i u, fun r => ?_, fun t => ?_⟩
  · rw [contDiff_pi]
    intro i
    exact hφ_cd i r
  · funext i
    exact hφ_eq i t

/-- Any continuous function `[0, 1] → ℝ` taking integer values is constant at endpoints. -/
lemma t4t_int_valued_const_Icc {h : ℝ → ℝ} (hc : Continuous h)
    (hint : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∃ m : ℤ, h τ = m) : h 1 = h 0 := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨m₀, hm₀⟩ := hint 0 ⟨le_rfl, zero_le_one⟩
    obtain ⟨m₁, hm₁⟩ := hint 1 ⟨zero_le_one, le_rfl⟩
    have hm_lt : m₁ < m₀ := by
      have : (m₁ : ℝ) < (m₀ : ℝ) := by linarith
      exact Int.cast_lt.mp this
    have hm_le : m₁ + 1 ≤ m₀ := hm_lt
    have hmid : h 0 - 1 / 2 ∈ Set.Icc (h 1) (h 0) := by
      refine ⟨?_, by linarith⟩
      have : (m₁ : ℝ) + 1 ≤ (m₀ : ℝ) := by exact_mod_cast hm_le
      linarith
    obtain ⟨c, hc01, hcm⟩ := intermediate_value_Icc' zero_le_one hc.continuousOn hmid
    obtain ⟨mc, hmc⟩ := hint c hc01
    have h2 : (2 * mc : ℤ) = 2 * m₀ - 1 := by
      have : ((2 * mc : ℤ) : ℝ) = ((2 * m₀ - 1 : ℤ) : ℝ) := by push_cast; linarith
      exact Int.cast_injective this
    omega
  · obtain ⟨m₀, hm₀⟩ := hint 0 ⟨le_rfl, zero_le_one⟩
    obtain ⟨m₁, hm₁⟩ := hint 1 ⟨zero_le_one, le_rfl⟩
    have hm_lt : m₀ < m₁ := by
      have : (m₀ : ℝ) < (m₁ : ℝ) := by linarith
      exact Int.cast_lt.mp this
    have hm_le : m₀ + 1 ≤ m₁ := hm_lt
    have hmid : h 0 + 1 / 2 ∈ Set.Icc (h 0) (h 1) := by
      refine ⟨by linarith, ?_⟩
      have : (m₀ : ℝ) + 1 ≤ (m₁ : ℝ) := by exact_mod_cast hm_le
      linarith
    obtain ⟨c, hc01, hcm⟩ := intermediate_value_Icc zero_le_one hc.continuousOn hmid
    obtain ⟨mc, hmc⟩ := hint c hc01
    have h2 : (2 * mc : ℤ) = 2 * m₀ + 1 := by
      have : ((2 * mc : ℤ) : ℝ) = ((2 * m₀ + 1 : ℤ) : ℝ) := by push_cast; linarith
      exact Int.cast_injective this
    omega

/-- Two continuous lifts `BarySimplex k → ℝ^4` of the same simplex in `T^4` differ by a constant
integer vector. -/
lemma t4t_lift_diff_const_int {k : ℕ} {σ₁ σ₂ : Simplex k (Fin 4 → ℝ)}
    (heq : pushSimplex t4_exp4 σ₁ = pushSimplex t4_exp4 σ₂) :
    ∃ m : Fin 4 → ℤ, ∀ t : BarySimplex k, ∀ i : Fin 4, σ₁ t i = σ₂ t i + m i := by
  let t₀ : BarySimplex k := _root_.stdSimplex.vertex 0
  have h0 : t4_exp4 (σ₁ t₀) = t4_exp4 (σ₂ t₀) :=
    congrArg (fun s : Simplex k (Fin 4 → ℂ) => s t₀) heq
  obtain ⟨m, hm⟩ := (t4t_exp4_eq_iff (σ₁ t₀) (σ₂ t₀)).mp h0
  refine ⟨m, fun t i => ?_⟩
  let cl : ℝ → ℝ := fun τ => max 0 (min 1 τ)
  have hcl_cont : Continuous cl := continuous_const.max (continuous_const.min continuous_id)
  have hcl_mem : ∀ τ, cl τ ∈ Set.Icc (0 : ℝ) 1 := fun τ =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let γ : ℝ → BarySimplex k := fun τ =>
    ⟨fun j => (1 - cl τ) * t₀.val j + cl τ * t.val j, by
      have hτ := hcl_mem τ
      refine ⟨fun j => add_nonneg (mul_nonneg (sub_nonneg.mpr hτ.2) (t₀.property.1 j))
        (mul_nonneg hτ.1 (t.property.1 j)), ?_⟩
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, t₀.property.2, t.property.2, mul_one]
      ring⟩
  have hγ_cont : Continuous γ := by
    refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
    exact ((continuous_const.sub hcl_cont).mul continuous_const).add
      (hcl_cont.mul continuous_const)
  let h : ℝ → ℝ := fun τ => σ₁ (γ τ) i - σ₂ (γ τ) i
  have hh_cont : Continuous h :=
    ((continuous_apply i).comp (σ₁.continuous.comp hγ_cont)).sub
      ((continuous_apply i).comp (σ₂.continuous.comp hγ_cont))
  have hh_int : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∃ n : ℤ, h τ = n := fun τ _ => by
    have hτ : t4_exp4 (σ₁ (γ τ)) = t4_exp4 (σ₂ (γ τ)) :=
      congrArg (fun s : Simplex k (Fin 4 → ℂ) => s (γ τ)) heq
    exact (t4t_exp1_eq_iff _ _).mp (congrFun hτ i)
  have hconst := t4t_int_valued_const_Icc hh_cont hh_int
  have hγ0 : γ 0 = t₀ := by
    apply Subtype.ext; funext j; simp [γ, cl]
  have hγ1 : γ 1 = t := by
    apply Subtype.ext; funext j; simp [γ, cl]
  dsimp only [h] at hconst
  rw [hγ0, hγ1] at hconst
  linarith [hm i]

/-- Canonical smooth lift of a smooth simplex in `T^4` to `ℝ^4`. -/
noncomputable def t4t_liftSimplex {k : ℕ} (s : Simplex k (Fin 4 → ℂ)) :
    Simplex k (Fin 4 → ℝ) := by
  classical
  exact if h : IsSmoothSimplex s ∧ ∀ t, s t ∈ t4_T4 then
    let φ := Classical.choose (t4t_lift_simplex4 h.1 h.2)
    ⟨fun t => φ (fun i => t.val i.succ),
      ((Classical.choose_spec (t4t_lift_simplex4 h.1 h.2)).1 0).continuous.comp
        (continuous_pi fun i => (continuous_apply i.succ).comp continuous_subtype_val)⟩
  else 0

lemma t4t_liftSimplex_isSmooth {k : ℕ} {s : Simplex k (Fin 4 → ℂ)}
    (hsS : IsSmoothSimplex s) (hsT : ∀ t, s t ∈ t4_T4) :
    IsSmoothSimplex (t4t_liftSimplex s) := by
  classical
  have h : IsSmoothSimplex s ∧ ∀ t, s t ∈ t4_T4 := ⟨hsS, hsT⟩
  simp only [t4t_liftSimplex, dif_pos h]
  have hspec := Classical.choose_spec (t4t_lift_simplex4 h.1 h.2)
  exact ⟨Classical.choose (t4t_lift_simplex4 h.1 h.2), hspec.1, fun _ => rfl⟩

lemma t4t_push_liftSimplex {k : ℕ} {s : Simplex k (Fin 4 → ℂ)}
    (hsS : IsSmoothSimplex s) (hsT : ∀ t, s t ∈ t4_T4) :
    pushSimplex t4_exp4 (t4t_liftSimplex s) = s := by
  classical
  have h : IsSmoothSimplex s ∧ ∀ t, s t ∈ t4_T4 := ⟨hsS, hsT⟩
  ext t i
  change t4_exp4 (t4t_liftSimplex s t) i = s t i
  simp only [t4t_liftSimplex, dif_pos h, ContinuousMap.coe_mk]
  exact congrFun ((Classical.choose_spec (t4t_lift_simplex4 h.1 h.2)).2 t) i

lemma t4t_pushChain_prism {m : ℕ} {E F G : Type*}
    [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace G]
    (f : C(F, G)) (H : C(ℝ × E, F)) (c : Chain m E) :
    pushChain f (prism H c) = prism (f.comp H) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single s q =>
    rw [single_eq_smul s q, map_smul, map_smul, map_smul, prism_single, prism_single]
    congr 1
    rw [map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [single_eq_smul (prismSimplex H s p) ((-1 : ℚ) ^ p.val), map_smul, pushChain_single,
      ← single_eq_smul]
    rfl

/-- Affine vertex tuple of a simplex in `ℝ^4`. -/
noncomputable def t4t_affVerts {k : ℕ} (σ : Simplex k (Fin 4 → ℝ)) : Fin (k + 1) → (Fin 4 → ℝ) :=
  fun j => σ (_root_.stdSimplex.vertex j)

/-- Affine replacement of a simplex in `ℝ^4`. -/
noncomputable def t4t_linSimplex {k : ℕ} (σ : Simplex k (Fin 4 → ℝ)) : Simplex k (Fin 4 → ℝ) :=
  t4_affSimplex (t4t_affVerts σ)

/-- Straight-line homotopy in `ℝ^4` from `σ` to `t4t_linSimplex σ`. -/
noncomputable def t4t_straightHom {k : ℕ} (σ : Simplex k (Fin 4 → ℝ)) :
    C(ℝ × BarySimplex k, Fin 4 → ℝ) :=
  ⟨fun p => (1 - p.1) • σ p.2 + p.1 • t4t_linSimplex σ p.2,
    ((continuous_const.sub continuous_fst).smul (σ.continuous.comp continuous_snd)).add
      (continuous_fst.smul ((t4t_linSimplex σ).continuous.comp continuous_snd))⟩

/-- Straight-line prism in `T^4` associated to `σ : Simplex k (Fin 4 → ℝ)`. -/
noncomputable def t4t_straightPrism {k : ℕ} (σ : Simplex k (Fin 4 → ℝ)) :
    Chain (k + 1) (Fin 4 → ℂ) :=
  pushChain t4_exp4 (prism (t4t_straightHom σ) (Finsupp.single (ContinuousMap.id (BarySimplex k)) 1))

lemma t4t_chainIn_straightPrism {k : ℕ} (σ : Simplex k (Fin 4 → ℝ)) :
    ChainIn t4_T4 (t4t_straightPrism σ) :=
  chainIn_pushChain t4_exp4 (fun x _ => t4_exp4_mem x) (fun _ _ _ => Set.mem_univ _)

lemma t4t_isSmoothChain_straightPrism {k : ℕ} {σ : Simplex k (Fin 4 → ℝ)}
    (hσ : IsSmoothSimplex σ) : IsSmoothChain (t4t_straightPrism σ) := by
  refine isSmoothChain_pushChain t4_exp4_contDiff ?_
  rw [← mem_smoothChains_iff, prism_single]
  refine Submodule.sum_mem _ fun p _ => Finsupp.single_mem_supported ℚ _ ?_
  obtain ⟨g, hg, hgs⟩ := hσ
  obtain ⟨gl, hgl, hgls⟩ := t4_affSimplex_isSmooth (t4t_affVerts σ)
  refine ⟨fun u => (1 - prismTimeAff k p u) • g (prismSpaceAff k p u) +
      prismTimeAff k p u • gl (prismSpaceAff k p u), ?_, ?_⟩
  · intro r
    have ht := contDiff_prismTimeAff k p r
    have hs := contDiff_prismSpaceAff k p r
    exact ((contDiff_const.sub ht).smul ((hg r).comp hs)).add (ht.smul ((hgl r).comp hs))
  · intro t
    change (1 - prismTimeAff k p (fun l => t.val l.succ)) •
        g (prismSpaceAff k p (fun l => t.val l.succ)) +
      prismTimeAff k p (fun l => t.val l.succ) •
        gl (prismSpaceAff k p (fun l => t.val l.succ)) =
      t4t_straightHom σ (prismTime k p t, prismSpace k p t)
    rw [prismTimeAff_bary, prismSpaceAff_bary, hgs, hgls]
    rfl

lemma t4t_straightPrism_invariant {k : ℕ} {σ₁ σ₂ : Simplex k (Fin 4 → ℝ)}
    (heq : pushSimplex t4_exp4 σ₁ = pushSimplex t4_exp4 σ₂) :
    t4t_straightPrism σ₁ = t4t_straightPrism σ₂ := by
  obtain ⟨m, hm⟩ := t4t_lift_diff_const_int heq
  unfold t4t_straightPrism
  rw [t4t_pushChain_prism, t4t_pushChain_prism]
  have hH : t4_exp4.comp (t4t_straightHom σ₁) = t4_exp4.comp (t4t_straightHom σ₂) := by
    ext p i
    simp only [ContinuousMap.comp_apply, t4_exp4, ContinuousMap.coe_mk, t4t_straightHom,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, t4t_linSimplex, t4t_affSimplex_apply,
      t4t_affVerts, Finset.sum_apply]
    have hlin : ∑ j : Fin (k + 1), p.2.val j * σ₁ (_root_.stdSimplex.vertex j) i =
        (∑ j : Fin (k + 1), p.2.val j * σ₂ (_root_.stdSimplex.vertex j) i) + m i := by
      simp_rw [hm _ i, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, p.2.property.2, one_mul]
    rw [hm p.2 i, hlin]
    have hsum : (1 - p.1) * (σ₂ p.2 i + (m i : ℝ)) +
        p.1 * ((∑ j, p.2.val j * σ₂ (_root_.stdSimplex.vertex j) i) + (m i : ℝ)) =
        ((1 - p.1) * σ₂ p.2 i + p.1 * (∑ j, p.2.val j * σ₂ (_root_.stdSimplex.vertex j) i)) +
          (m i : ℝ) := by ring
    rw [hsum]
    exact t4t_exp1_add_int _ (m i)
  rw [hH]

lemma t4t_simplexFace_linSimplex {m : ℕ} (σ : Simplex (m + 1) (Fin 4 → ℝ)) (i : Fin (m + 2)) :
    simplexFace (t4t_linSimplex σ) i = t4t_linSimplex (simplexFace σ i) := by
  unfold t4t_linSimplex
  rw [t4_simplexFace_affSimplex]
  congr 1
  funext j
  simp only [Function.comp_apply, t4t_affVerts]
  change σ (_root_.stdSimplex.vertex (i.succAbove j)) =
    σ (_root_.stdSimplex.map i.succAbove (_root_.stdSimplex.vertex j))
  congr 1
  ext l
  change (Pi.single (i.succAbove j) (1 : ℝ) : Fin (m + 2) → ℝ) l =
    (FunOnFinite.linearMap ℝ ℝ i.succAbove (Pi.single j (1 : ℝ) : Fin (m + 1) → ℝ)) l
  rw [FunOnFinite.linearMap_apply_apply]
  refine Fin.succAboveCases i ?_ (fun a => ?_) l
  · rw [Finset.sum_eq_zero]
    · rw [Pi.single_eq_of_ne (Fin.succAbove_ne i _).symm]
    · intro x hx
      have hx' : i.succAbove x = i := (Finset.mem_filter.mp hx).2
      exact absurd hx' (Fin.succAbove_ne i x)
  · rw [Finset.sum_eq_single a]
    · simp [Pi.single_apply, Fin.succAbove_right_injective.eq_iff]
    · intro b hbFilt hb
      exact absurd (Fin.succAbove_right_injective (Finset.mem_filter.mp hbFilt).2) hb
    · intro ha
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ a, (rfl : i.succAbove a = i.succAbove a)⟩) ha

lemma t4t_straightPrism_face {m : ℕ} (σ : Simplex (m + 1) (Fin 4 → ℝ)) (i : Fin (m + 2)) :
    pushChain t4_exp4 (prism (t4t_straightHom σ)
      (Finsupp.single (simplexFace (ContinuousMap.id (BarySimplex (m + 1))) i) 1)) =
      t4t_straightPrism (simplexFace σ i) := by
  unfold t4t_straightPrism
  rw [t4t_pushChain_prism, t4t_pushChain_prism, prism_single, prism_single]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  ext t j
  change t4_exp4 (t4t_straightHom σ (prismTime m p t,
      simplexFace (ContinuousMap.id (BarySimplex (m + 1))) i (prismSpace m p t))) j =
    t4_exp4 (t4t_straightHom (simplexFace σ i) (prismTime m p t, prismSpace m p t)) j
  have h1 : σ (simplexFace (ContinuousMap.id (BarySimplex (m + 1))) i (prismSpace m p t)) =
      simplexFace σ i (prismSpace m p t) := rfl
  have h2 : t4t_linSimplex σ
      (simplexFace (ContinuousMap.id (BarySimplex (m + 1))) i (prismSpace m p t)) =
      t4t_linSimplex (simplexFace σ i) (prismSpace m p t) := by
    rw [← t4t_simplexFace_linSimplex σ i]
    rfl
  dsimp only [t4t_straightHom, ContinuousMap.coe_mk]
  rw [h1, h2]

lemma t4t_straightPrism_boundary {m : ℕ} (σ : Simplex (m + 1) (Fin 4 → ℝ)) :
    boundary (m + 1) (t4t_straightPrism σ) =
      Finsupp.single (pushSimplex t4_exp4 (t4t_linSimplex σ)) 1 -
        Finsupp.single (pushSimplex t4_exp4 σ) 1 -
        ∑ i : Fin (m + 2), ((-1 : ℚ) ^ i.val) • t4t_straightPrism (simplexFace σ i) := by
  conv_lhs => unfold t4t_straightPrism
  rw [boundary_pushChain]
  have hpr := boundary_prism_add_prism_boundary (t4t_straightHom σ)
    (Finsupp.single (ContinuousMap.id (BarySimplex (m + 1))) (1 : ℚ))
  have hbd : boundary (m + 1)
      (prism (t4t_straightHom σ) (Finsupp.single (ContinuousMap.id (BarySimplex (m + 1))) 1)) =
      pushChain (homotopyAt (t4t_straightHom σ) 1)
        (Finsupp.single (ContinuousMap.id (BarySimplex (m + 1))) 1) -
      pushChain (homotopyAt (t4t_straightHom σ) 0)
        (Finsupp.single (ContinuousMap.id (BarySimplex (m + 1))) 1) -
      prism (t4t_straightHom σ)
        (boundary m (Finsupp.single (ContinuousMap.id (BarySimplex (m + 1))) 1)) :=
    eq_sub_of_add_eq hpr
  rw [hbd, map_sub, map_sub]
  have h1 : pushChain t4_exp4 (pushChain (homotopyAt (t4t_straightHom σ) 1)
      (Finsupp.single (ContinuousMap.id (BarySimplex (m + 1))) 1)) =
      Finsupp.single (pushSimplex t4_exp4 (t4t_linSimplex σ)) 1 := by
    rw [pushChain_single, pushChain_single]
    congr 1
    ext t i
    simp [pushSimplex, homotopyAt, t4t_straightHom]
  have h0 : pushChain t4_exp4 (pushChain (homotopyAt (t4t_straightHom σ) 0)
      (Finsupp.single (ContinuousMap.id (BarySimplex (m + 1))) 1)) =
      Finsupp.single (pushSimplex t4_exp4 σ) 1 := by
    rw [pushChain_single, pushChain_single]
    congr 1
    ext t i
    simp [pushSimplex, homotopyAt, t4t_straightHom]
  have hf : pushChain t4_exp4 (prism (t4t_straightHom σ)
      (boundary m (Finsupp.single (ContinuousMap.id (BarySimplex (m + 1))) 1))) =
      ∑ i : Fin (m + 2), ((-1 : ℚ) ^ i.val) • t4t_straightPrism (simplexFace σ i) := by
    rw [boundary, Finsupp.linearCombination_single, one_smul, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [single_eq_smul, map_smul, map_smul, t4t_straightPrism_face]
  rw [h1, h0, hf]

lemma t4t_homotopy_to_affine_aux {c : Chain 2 (Fin 4 → ℂ)}
    (hcX : ChainIn t4_T4 c) (hcS : IsSmoothChain c) (hcC : boundary 1 c = 0)
    (lift2 : Simplex 2 (Fin 4 → ℂ) → Simplex 2 (Fin 4 → ℝ))
    (hliftS : ∀ s, c s ≠ 0 → IsSmoothSimplex (lift2 s))
    (hliftP : ∀ s, c s ≠ 0 → pushSimplex t4_exp4 (lift2 s) = s) :
    ∃ (v : VChain (Fin 4 → ℝ) 2) (B : Chain 3 (Fin 4 → ℂ)),
      ChainIn t4_T4 B ∧ IsSmoothChain B ∧
      boundary 2 B = c - pushChain t4_exp4 (t4_realize v) := by
  let hom1 : Chain 1 (Fin 4 → ℂ) →ₗ[ℚ] Chain 2 (Fin 4 → ℂ) :=
    Finsupp.linearCombination ℚ fun e => t4t_straightPrism (t4t_liftSimplex e)
  let B : Chain 3 (Fin 4 → ℂ) := - ∑ s ∈ c.support, (c s) • t4t_straightPrism (lift2 s)
  let v : VChain (Fin 4 → ℝ) 2 := ∑ s ∈ c.support, Finsupp.single (t4t_affVerts (lift2 s)) (c s)
  have hc_sum : c = ∑ s ∈ c.support, (c s) • Finsupp.single s (1 : ℚ) := by
    ext u
    simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
    by_cases hu : u ∈ c.support
    · rw [Finset.sum_eq_single u]
      · simp
      · intro s _ hsu; simp [hsu]
      · intro h; exact absurd hu h
    · have hu0 : c u = 0 := by by_contra hne; exact hu (Finsupp.mem_support_iff.mpr hne)
      rw [hu0]
      symm
      refine Finset.sum_eq_zero fun s hs => ?_
      have hne : s ≠ u := fun h => by subst h; exact hu hs
      simp [hne]
  refine ⟨v, B, ?_, ?_, ?_⟩
  · refine p1a_chainIn_neg (p1a_chainIn_sum_finset c.support _ fun s _ => ?_)
    exact p1a_chainIn_smul (c s) (t4t_chainIn_straightPrism _)
  · refine isSmoothChain_neg (p1a_isSmoothChain_sum_finset c.support _ fun s hs => ?_)
    exact isSmoothChain_smul (c s)
      (t4t_isSmoothChain_straightPrism (hliftS s (Finsupp.mem_support_iff.mp hs)))
  · have hsum_hom : hom1 (boundary 1 c) = 0 := by rw [hcC, map_zero]
    have hface : ∀ s ∈ c.support, ∀ i : Fin 3,
        t4t_straightPrism (simplexFace (lift2 s) i) =
          t4t_straightPrism (t4t_liftSimplex (simplexFace s i)) := by
      intro s hs i
      have hs_ne : c s ≠ 0 := Finsupp.mem_support_iff.mp hs
      have hfsS : IsSmoothSimplex (simplexFace s i) :=
        isSmoothSimplex_face (hcS s hs_ne) i
      have hfsT : ∀ t, simplexFace s i t ∈ t4_T4 := fun t => hcX s hs_ne _
      refine t4t_straightPrism_invariant ?_
      rw [t4t_push_liftSimplex hfsS hfsT]
      change simplexFace (pushSimplex t4_exp4 (lift2 s)) i = simplexFace s i
      rw [hliftP s hs_ne]
    have hhom_eval : hom1 (boundary 1 c) = ∑ s ∈ c.support, (c s) • (∑ i : Fin 3,
        ((-1 : ℚ) ^ i.val) • t4t_straightPrism (t4t_liftSimplex (simplexFace s i))) := by
      conv_lhs => rw [hc_sum, map_sum (boundary 1), map_sum hom1]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_smul, map_smul]
      refine congrArg ((c s) • ·) ?_
      rw [boundary, Finsupp.linearCombination_single, one_smul, map_sum hom1]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [hom1]
      rw [Finsupp.linearCombination_single]
    have hbd_c : ∑ s ∈ c.support, (c s) • (∑ i : Fin 3,
        ((-1 : ℚ) ^ i.val) • t4t_straightPrism (simplexFace (lift2 s) i)) = 0 := by
      have h1 : (∑ s ∈ c.support, (c s) • (∑ i : Fin 3,
            ((-1 : ℚ) ^ i.val) • t4t_straightPrism (simplexFace (lift2 s) i))) =
          ∑ s ∈ c.support, (c s) • (∑ i : Fin 3,
            ((-1 : ℚ) ^ i.val) • t4t_straightPrism (t4t_liftSimplex (simplexFace s i))) := by
        refine Finset.sum_congr rfl fun s hs => congrArg ((c s) • ·) ?_
        refine Finset.sum_congr rfl fun i _ => congrArg (((-1 : ℚ) ^ i.val) • ·) (hface s hs i)
      rw [h1, ← hhom_eval, hsum_hom]
    have hbd_B : boundary 2 B =
        - ∑ s ∈ c.support, (c s) •
            (Finsupp.single (pushSimplex t4_exp4 (t4t_linSimplex (lift2 s))) 1 -
              Finsupp.single s 1) := by
      dsimp only [B]
      rw [map_neg, map_sum]
      refine congrArg Neg.neg ?_
      have hterm : ∑ s ∈ c.support, boundary 2 ((c s) • t4t_straightPrism (lift2 s)) =
          ∑ s ∈ c.support, (c s) •
            (Finsupp.single (pushSimplex t4_exp4 (t4t_linSimplex (lift2 s))) 1 -
              Finsupp.single s 1) -
          ∑ s ∈ c.support, (c s) • (∑ i : Fin 3,
            ((-1 : ℚ) ^ i.val) • t4t_straightPrism (simplexFace (lift2 s) i)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun s hs => ?_
        have hsp := t4t_straightPrism_boundary (m := 1) (lift2 s)
        rw [hliftP s (Finsupp.mem_support_iff.mp hs)] at hsp
        rw [map_smul, hsp, smul_sub]
      rw [hterm, hbd_c, sub_zero]
    rw [hbd_B]
    have hv_eq : pushChain t4_exp4 (t4_realize v) = ∑ s ∈ c.support, (c s) •
        Finsupp.single (pushSimplex t4_exp4 (t4t_linSimplex (lift2 s))) 1 := by
      dsimp only [v]
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [t4t_realize_single, pushChain_single, single_eq_smul]
      have hlin : t4_affSimplex (t4t_affVerts (lift2 s)) = t4t_linSimplex (lift2 s) := rfl
      rw [hlin]
    have hdiff : c - pushChain t4_exp4 (t4_realize v) =
        - ∑ s ∈ c.support, (c s) •
            (Finsupp.single (pushSimplex t4_exp4 (t4t_linSimplex (lift2 s))) 1 -
              Finsupp.single s 1) := by
      conv_lhs => rw [hc_sum, hv_eq]
      rw [← Finset.sum_sub_distrib]
      simp only [smul_sub, Finset.sum_sub_distrib]
      abel
    exact hdiff.symm

lemma t4t_homotopy_to_affine {c : Chain 2 (Fin 4 → ℂ)}
    (hcX : ChainIn t4_T4 c) (hcS : IsSmoothChain c) (hcC : boundary 1 c = 0) :
    ∃ (v : VChain (Fin 4 → ℝ) 2) (B : Chain 3 (Fin 4 → ℂ)),
      ChainIn t4_T4 B ∧ IsSmoothChain B ∧
      boundary 2 B = c - pushChain t4_exp4 (t4_realize v) :=
  t4t_homotopy_to_affine_aux hcX hcS hcC t4t_liftSimplex
    (fun s hs => t4t_liftSimplex_isSmooth (hcS s hs) (hcX s hs))
    (fun s hs => t4t_push_liftSimplex (hcS s hs) (hcX s hs))

/-! ### 4. Lattice Homology Reduction -/

/-- Componentwise integer floor `ℝ^4 → ℤ^4`. -/
noncomputable def t4t_vfloorZ (p : Fin 4 → ℝ) : Fin 4 → ℤ := fun i => Int.floor (p i)

/-- Componentwise cast `ℤ^4 → ℝ^4`. -/
def t4t_z2r (m : Fin 4 → ℤ) : Fin 4 → ℝ := fun i => (m i : ℝ)

lemma t4t_vfloorZ_add_int (p : Fin 4 → ℝ) (m : Fin 4 → ℤ) :
    t4t_vfloorZ (fun i => p i + m i) = fun i => t4t_vfloorZ p i + m i := by
  funext i
  exact Int.floor_add_intCast (p i) (m i)

noncomputable def t4t_floorPrism1 : VChain (Fin 4 → ℝ) 1 →ₗ[ℚ] VChain (Fin 4 → ℝ) 2 :=
  Finsupp.linearCombination ℚ fun v =>
    Finsupp.single ![v 0, v 1, t4t_z2r (t4t_vfloorZ (v 1))] 1 -
      Finsupp.single ![v 0, t4t_z2r (t4t_vfloorZ (v 0)), t4t_z2r (t4t_vfloorZ (v 1))] 1

noncomputable def t4t_floorPrism2 : VChain (Fin 4 → ℝ) 2 →ₗ[ℚ] VChain (Fin 4 → ℝ) 3 :=
  Finsupp.linearCombination ℚ fun v =>
    Finsupp.single ![v 0, v 1, v 2, t4t_z2r (t4t_vfloorZ (v 2))] 1 -
      Finsupp.single ![v 0, v 1, t4t_z2r (t4t_vfloorZ (v 1)), t4t_z2r (t4t_vfloorZ (v 2))] 1 +
      Finsupp.single ![v 0, t4t_z2r (t4t_vfloorZ (v 0)), t4t_z2r (t4t_vfloorZ (v 1)),
        t4t_z2r (t4t_vfloorZ (v 2))] 1

lemma t4t_vboundary_floorPrism2 (c : VChain (Fin 4 → ℝ) 2) :
    vboundary (Fin 4 → ℝ) 2 (t4t_floorPrism2 c) - t4t_floorPrism1 (vboundary (Fin 4 → ℝ) 1 c) =
      vmap (t4t_z2r ∘ t4t_vfloorZ) c - c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add]
    calc
      (vboundary _ 2 (t4t_floorPrism2 a) + vboundary _ 2 (t4t_floorPrism2 b)) -
        (t4t_floorPrism1 (vboundary _ 1 a) + t4t_floorPrism1 (vboundary _ 1 b))
          = (vboundary _ 2 (t4t_floorPrism2 a) - t4t_floorPrism1 (vboundary _ 1 a)) +
            (vboundary _ 2 (t4t_floorPrism2 b) - t4t_floorPrism1 (vboundary _ 1 b)) := by abel
      _ = (vmap (t4t_z2r ∘ t4t_vfloorZ) a - a) + (vmap (t4t_z2r ∘ t4t_vfloorZ) b - b) := by rw [ha, hb]
      _ = (vmap (t4t_z2r ∘ t4t_vfloorZ) a + vmap (t4t_z2r ∘ t4t_vfloorZ) b) - (a + b) := by abel
  | single v q =>
    rw [single_eq_smul, map_smul, map_smul, map_smul, map_smul, map_smul, ← smul_sub, ← smul_sub]
    congr 1
    dsimp only [t4t_floorPrism2, t4t_floorPrism1]
    rw [Finsupp.linearCombination_single, one_smul, map_add, map_sub]
    simp only [vboundary_single, map_sum]
    rw [Fin.sum_univ_three, Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four]
    simp only [Fin.isValue, Fin.val_zero, pow_zero, mul_one, Fin.val_one, pow_one, mul_neg,
      Fin.val_two, show (3 : Fin 4).val = 3 from rfl]
    norm_num only
    simp only [Finsupp.single_neg, map_neg, Finsupp.linearCombination_single, one_smul, vmap_single]
    have hf0 : ![v 0, v 1, v 2, t4t_z2r (t4t_vfloorZ (v 2))] ∘ (0 : Fin 4).succAbove =
        ![v 1, v 2, t4t_z2r (t4t_vfloorZ (v 2))] := by
      funext j; fin_cases j <;> rfl
    have hf1 : ![v 0, v 1, v 2, t4t_z2r (t4t_vfloorZ (v 2))] ∘ (1 : Fin 4).succAbove =
        ![v 0, v 2, t4t_z2r (t4t_vfloorZ (v 2))] := by
      funext j; fin_cases j <;> rfl
    have hf2 : ![v 0, v 1, v 2, t4t_z2r (t4t_vfloorZ (v 2))] ∘ (2 : Fin 4).succAbove =
        ![v 0, v 1, t4t_z2r (t4t_vfloorZ (v 2))] := by
      funext j; fin_cases j <;> rfl
    have hf3 : ![v 0, v 1, v 2, t4t_z2r (t4t_vfloorZ (v 2))] ∘ (3 : Fin 4).succAbove = v := by
      funext j; fin_cases j <;> rfl
    have hg0 : ![v 0, v 1, t4t_z2r (t4t_vfloorZ (v 1)), t4t_z2r (t4t_vfloorZ (v 2))] ∘
        (0 : Fin 4).succAbove = ![v 1, t4t_z2r (t4t_vfloorZ (v 1)), t4t_z2r (t4t_vfloorZ (v 2))] := by
      funext j; fin_cases j <;> rfl
    have hg1 : ![v 0, v 1, t4t_z2r (t4t_vfloorZ (v 1)), t4t_z2r (t4t_vfloorZ (v 2))] ∘
        (1 : Fin 4).succAbove = ![v 0, t4t_z2r (t4t_vfloorZ (v 1)), t4t_z2r (t4t_vfloorZ (v 2))] := by
      funext j; fin_cases j <;> rfl
    have hg2 : ![v 0, v 1, t4t_z2r (t4t_vfloorZ (v 1)), t4t_z2r (t4t_vfloorZ (v 2))] ∘
        (2 : Fin 4).succAbove = ![v 0, v 1, t4t_z2r (t4t_vfloorZ (v 2))] := by
      funext j; fin_cases j <;> rfl
    have hg3 : ![v 0, v 1, t4t_z2r (t4t_vfloorZ (v 1)), t4t_z2r (t4t_vfloorZ (v 2))] ∘
        (3 : Fin 4).succAbove = ![v 0, v 1, t4t_z2r (t4t_vfloorZ (v 1))] := by
      funext j; fin_cases j <;> rfl
    have hh0 : ![v 0, t4t_z2r (t4t_vfloorZ (v 0)), t4t_z2r (t4t_vfloorZ (v 1)),
        t4t_z2r (t4t_vfloorZ (v 2))] ∘ (0 : Fin 4).succAbove =
        (t4t_z2r ∘ t4t_vfloorZ) ∘ v := by
      funext j; fin_cases j <;> rfl
    have hh1 : ![v 0, t4t_z2r (t4t_vfloorZ (v 0)), t4t_z2r (t4t_vfloorZ (v 1)),
        t4t_z2r (t4t_vfloorZ (v 2))] ∘ (1 : Fin 4).succAbove =
        ![v 0, t4t_z2r (t4t_vfloorZ (v 1)), t4t_z2r (t4t_vfloorZ (v 2))] := by
      funext j; fin_cases j <;> rfl
    have hh2 : ![v 0, t4t_z2r (t4t_vfloorZ (v 0)), t4t_z2r (t4t_vfloorZ (v 1)),
        t4t_z2r (t4t_vfloorZ (v 2))] ∘ (2 : Fin 4).succAbove =
        ![v 0, t4t_z2r (t4t_vfloorZ (v 0)), t4t_z2r (t4t_vfloorZ (v 2))] := by
      funext j; fin_cases j <;> rfl
    have hh3 : ![v 0, t4t_z2r (t4t_vfloorZ (v 0)), t4t_z2r (t4t_vfloorZ (v 1)),
        t4t_z2r (t4t_vfloorZ (v 2))] ∘ (3 : Fin 4).succAbove =
        ![v 0, t4t_z2r (t4t_vfloorZ (v 0)), t4t_z2r (t4t_vfloorZ (v 1))] := by
      funext j; fin_cases j <;> rfl
    have he0 : v ∘ (0 : Fin 3).succAbove = ![v 1, v 2] := by funext j; fin_cases j <;> rfl
    have he1 : v ∘ (1 : Fin 3).succAbove = ![v 0, v 2] := by funext j; fin_cases j <;> rfl
    have he2 : v ∘ (2 : Fin 3).succAbove = ![v 0, v 1] := by funext j; fin_cases j <;> rfl
    rw [hf0, hf1, hf2, hf3, hg0, hg1, hg2, hg3, hh0, hh1, hh2, hh3, he0, he1, he2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    abel

lemma t4t_floorPrism1_invariant {e₁ e₂ : Fin 2 → (Fin 4 → ℝ)}
    (heq : pushSimplex t4_exp4 (t4_affSimplex e₁) = pushSimplex t4_exp4 (t4_affSimplex e₂)) :
    pushChain t4_exp4 (t4_realize (t4t_floorPrism1 (Finsupp.single e₁ 1))) =
      pushChain t4_exp4 (t4_realize (t4t_floorPrism1 (Finsupp.single e₂ 1))) := by
  obtain ⟨m, hm⟩ := t4t_lift_diff_const_int heq
  have hm0 : ∀ i, e₁ 0 i = e₂ 0 i + m i := fun i => by
    simpa [t4t_affSimplex_vertex] using hm (_root_.stdSimplex.vertex 0) i
  have hm1 : ∀ i, e₁ 1 i = e₂ 1 i + m i := fun i => by
    simpa [t4t_affSimplex_vertex] using hm (_root_.stdSimplex.vertex 1) i
  have hf0 : t4t_vfloorZ (e₁ 0) = fun i => t4t_vfloorZ (e₂ 0) i + m i := by
    have he : e₁ 0 = fun i => e₂ 0 i + m i := funext hm0
    rw [he, t4t_vfloorZ_add_int]
  have hf1 : t4t_vfloorZ (e₁ 1) = fun i => t4t_vfloorZ (e₂ 1) i + m i := by
    have he : e₁ 1 = fun i => e₂ 1 i + m i := funext hm1
    rw [he, t4t_vfloorZ_add_int]
  dsimp only [t4t_floorPrism1]
  simp only [Finsupp.linearCombination_single, one_smul, map_sub, t4t_realize_single, pushChain_single]
  have ha : ![e₁ 0, e₁ 1, t4t_z2r (t4t_vfloorZ (e₁ 1))] =
      fun j i => ![e₂ 0, e₂ 1, t4t_z2r (t4t_vfloorZ (e₂ 1))] j i + m i := by
    funext j i
    fin_cases j
    · exact hm0 i
    · exact hm1 i
    · simp [t4t_z2r, hf1]
  have hb : ![e₁ 0, t4t_z2r (t4t_vfloorZ (e₁ 0)), t4t_z2r (t4t_vfloorZ (e₁ 1))] =
      fun j i => ![e₂ 0, t4t_z2r (t4t_vfloorZ (e₂ 0)), t4t_z2r (t4t_vfloorZ (e₂ 1))] j i + m i := by
    funext j i
    fin_cases j
    · exact hm0 i
    · simp [t4t_z2r, hf0]
    · simp [t4t_z2r, hf1]
  rw [ha, hb, t4t_exp4_affSimplex_add_int, t4t_exp4_affSimplex_add_int]

lemma t4t_vmap_comp {P Q R : Type*} {k : ℕ} (g : Q → R) (f : P → Q) (c : VChain P k) :
    vmap (g ∘ f) c = vmap g (vmap f c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single x q => simp [vmap_single, Function.comp_assoc]

lemma t4t_floor_homotopy {v : VChain (Fin 4 → ℝ) 2}
    (hvC : boundary 1 (pushChain t4_exp4 (t4_realize v)) = 0) :
    ∃ (w : VChain (Fin 4 → ℤ) 2) (B : Chain 3 (Fin 4 → ℂ)),
      ChainIn t4_T4 B ∧ IsSmoothChain B ∧
      boundary 2 B = pushChain t4_exp4 (t4_realize v) -
        pushChain t4_exp4 (t4_realize (vmap t4t_z2r w)) := by
  classical
  let F : Chain 1 (Fin 4 → ℂ) →ₗ[ℚ] Chain 2 (Fin 4 → ℂ) :=
    Finsupp.linearCombination ℚ fun s =>
      if h : ∃ e : Fin 2 → (Fin 4 → ℝ), pushSimplex t4_exp4 (t4_affSimplex e) = s then
        pushChain t4_exp4 (t4_realize (t4t_floorPrism1 (Finsupp.single (Classical.choose h) 1)))
      else 0
  have hF_eval : ∀ u : VChain (Fin 4 → ℝ) 1,
      pushChain t4_exp4 (t4_realize (t4t_floorPrism1 u)) =
        F (pushChain t4_exp4 (t4_realize u)) := by
    intro u
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | single e q =>
      rw [single_eq_smul e q, map_smul, map_smul, map_smul, map_smul, map_smul, map_smul]
      congr 1
      rw [t4t_realize_single, pushChain_single]
      have h : ∃ e' : Fin 2 → (Fin 4 → ℝ),
          pushSimplex t4_exp4 (t4_affSimplex e') = pushSimplex t4_exp4 (t4_affSimplex e) := ⟨e, rfl⟩
      dsimp only [F]
      rw [Finsupp.linearCombination_single, one_smul, dif_pos h]
      exact (t4t_floorPrism1_invariant (Classical.choose_spec h)).symm
  have hkill : pushChain t4_exp4 (t4_realize (t4t_floorPrism1 (vboundary (Fin 4 → ℝ) 1 v))) = 0 := by
    rw [hF_eval, ← t4_boundary_realize, ← boundary_pushChain, hvC, map_zero]
  let w : VChain (Fin 4 → ℤ) 2 := vmap t4t_vfloorZ v
  let B : Chain 3 (Fin 4 → ℂ) := - pushChain t4_exp4 (t4_realize (t4t_floorPrism2 v))
  refine ⟨w, B, ?_, ?_, ?_⟩
  · exact p1a_chainIn_neg (chainIn_pushChain t4_exp4 (fun x _ => t4_exp4_mem x)
      (fun _ _ _ => Set.mem_univ _))
  · exact isSmoothChain_neg (isSmoothChain_pushChain t4_exp4_contDiff
      (t4t_isSmoothChain_realize _))
  · have htot := congrArg (fun x => pushChain t4_exp4 (t4_realize x))
      (t4t_vboundary_floorPrism2 v)
    simp only [map_sub] at htot
    rw [← t4_boundary_realize, ← boundary_pushChain, hkill, sub_zero] at htot
    rw [t4t_vmap_comp] at htot
    dsimp only [B]
    rw [map_neg, htot]
    abel

/-! ### 4b. Bar Resolution Reduction on Z^4 -/

abbrev T4Bar1 := (Fin 4 → ℤ) →₀ ℚ
abbrev T4Bar2 := ((Fin 4 → ℤ) × (Fin 4 → ℤ)) →₀ ℚ
abbrev T4Bar3 := ((Fin 4 → ℤ) × (Fin 4 → ℤ) × (Fin 4 → ℤ)) →₀ ℚ

noncomputable def t4t_bar1 (a : Fin 4 → ℤ) : Simplex 1 (Fin 4 → ℂ) :=
  pushSimplex t4_exp4 (t4_affSimplex ![0, t4t_z2r a])

noncomputable def t4t_bar2 (a b : Fin 4 → ℤ) : Simplex 2 (Fin 4 → ℂ) :=
  pushSimplex t4_exp4 (t4_affSimplex ![0, t4t_z2r a, t4t_z2r (a + b)])

noncomputable def t4t_bar3 (a b c : Fin 4 → ℤ) : Simplex 3 (Fin 4 → ℂ) :=
  pushSimplex t4_exp4 (t4_affSimplex ![0, t4t_z2r a, t4t_z2r (a + b), t4t_z2r (a + b + c)])

lemma t4t_bar1_injective : Function.Injective t4t_bar1 := by
  intro a b h
  obtain ⟨m, hm⟩ := t4t_lift_diff_const_int h
  have h0 : ∀ i, (0 : ℝ) = (0 : ℝ) + m i := fun i => by
    simpa [t4t_affSimplex_vertex] using hm (_root_.stdSimplex.vertex 0) i
  have hm0 : ∀ i, m i = 0 := fun i => by
    have hmi : ((m i : ℤ) : ℝ) = 0 := by linarith [h0 i]
    exact Int.cast_eq_zero.mp hmi
  have h1 : ∀ i, (a i : ℝ) = (b i : ℝ) + m i := fun i => by
    simpa [t4t_affSimplex_vertex, t4t_z2r] using hm (_root_.stdSimplex.vertex 1) i
  funext i
  have hEq : (a i : ℝ) = (b i : ℝ) := by
    have := h1 i
    rw [hm0 i, Int.cast_zero, add_zero] at this
    exact this
  exact Int.cast_injective hEq

noncomputable def t4t_barB2 : T4Bar2 →ₗ[ℚ] T4Bar1 :=
  Finsupp.linearCombination ℚ fun p =>
    Finsupp.single p.2 1 - Finsupp.single (p.1 + p.2) 1 + Finsupp.single p.1 1

noncomputable def t4t_barB3 : T4Bar3 →ₗ[ℚ] T4Bar2 :=
  Finsupp.linearCombination ℚ fun p =>
    Finsupp.single (p.2.1, p.2.2) 1 - Finsupp.single (p.1 + p.2.1, p.2.2) 1 +
      Finsupp.single (p.1, p.2.1 + p.2.2) 1 - Finsupp.single (p.1, p.2.1) 1

noncomputable def t4t_realizeBar1 : T4Bar1 →ₗ[ℚ] Chain 1 (Fin 4 → ℂ) :=
  Finsupp.lmapDomain ℚ ℚ t4t_bar1

noncomputable def t4t_realizeBar2 : T4Bar2 →ₗ[ℚ] Chain 2 (Fin 4 → ℂ) :=
  Finsupp.lmapDomain ℚ ℚ (fun p => t4t_bar2 p.1 p.2)

noncomputable def t4t_realizeBar3 : T4Bar3 →ₗ[ℚ] Chain 3 (Fin 4 → ℂ) :=
  Finsupp.lmapDomain ℚ ℚ (fun p => t4t_bar3 p.1 p.2.1 p.2.2)

lemma t4t_realizeBar1_injective : Function.Injective t4t_realizeBar1 :=
  Finsupp.mapDomain_injective t4t_bar1_injective

lemma t4t_chainIn_realizeBar3 (b : T4Bar3) : ChainIn t4_T4 (t4t_realizeBar3 b) := by
  induction b using Finsupp.induction_linear with
  | zero => intro s hs; simp at hs
  | add x y hx hy => rw [map_add]; exact p1a_chainIn_add hx hy
  | single p q =>
    rw [t4t_realizeBar3, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    exact p1a_chainIn_single (fun t => t4_exp4_mem _) q

lemma t4t_isSmoothChain_realizeBar3 (b : T4Bar3) : IsSmoothChain (t4t_realizeBar3 b) := by
  induction b using Finsupp.induction_linear with
  | zero => exact isSmoothChain_zero
  | add x y hx hy => rw [map_add]; exact isSmoothChain_add hx hy
  | single p q =>
    rw [t4t_realizeBar3, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    exact isSmoothChain_single
      (isSmoothSimplex_pushSimplex t4_exp4_contDiff (t4_affSimplex_isSmooth _)) q

lemma t4t_boundary_realizeBar2 (z : T4Bar2) :
    boundary 1 (t4t_realizeBar2 z) = t4t_realizeBar1 (t4t_barB2 z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single p q =>
    rw [single_eq_smul p q, map_smul, map_smul, map_smul, map_smul]
    congr 1
    simp only [t4t_realizeBar2, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    rw [t4t_barB2, Finsupp.linearCombination_single, one_smul, map_add, map_sub]
    simp only [t4t_realizeBar1, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    rw [boundary, Finsupp.linearCombination_single, one_smul, Fin.sum_univ_three]
    simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one, Fin.val_two]
    norm_num only
    simp only [Finsupp.single_neg, t4t_bar2, simplexFace_pushSimplex, t4_simplexFace_affSimplex]
    have h0 : pushSimplex t4_exp4
        (t4_affSimplex (![0, t4t_z2r p.1, t4t_z2r (p.1 + p.2)] ∘ (0 : Fin 3).succAbove)) =
        t4t_bar1 p.2 := by
      have heq : (![0, t4t_z2r p.1, t4t_z2r (p.1 + p.2)] ∘ (0 : Fin 3).succAbove) =
          fun j i => ![0, t4t_z2r p.2] j i + (p.1 i : ℝ) := by
        funext j i; (fin_cases j <;> simp [t4t_z2r]); ring
      rw [heq]
      exact t4t_exp4_affSimplex_add_int _ _
    have h1 : pushSimplex t4_exp4
        (t4_affSimplex (![0, t4t_z2r p.1, t4t_z2r (p.1 + p.2)] ∘ (1 : Fin 3).succAbove)) =
        t4t_bar1 (p.1 + p.2) := by
      congr 1
    have h2 : pushSimplex t4_exp4
        (t4_affSimplex (![0, t4t_z2r p.1, t4t_z2r (p.1 + p.2)] ∘ (2 : Fin 3).succAbove)) =
        t4t_bar1 p.1 := by
      congr 1
    rw [h0, h1, h2]
    abel

lemma t4t_boundary_realizeBar3 (b : T4Bar3) :
    boundary 2 (t4t_realizeBar3 b) = t4t_realizeBar2 (t4t_barB3 b) := by
  induction b using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single p q =>
    rw [single_eq_smul p q, map_smul, map_smul, map_smul, map_smul]
    congr 1
    simp only [t4t_realizeBar3, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    rw [t4t_barB3, Finsupp.linearCombination_single, one_smul, map_sub, map_add, map_sub]
    simp only [t4t_realizeBar2, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    rw [boundary, Finsupp.linearCombination_single, one_smul, Fin.sum_univ_four]
    simp only [Fin.isValue, Fin.val_zero, pow_zero, Fin.val_one, pow_one, Fin.val_two,
      show (3 : Fin 4).val = 3 from rfl]
    norm_num only
    simp only [Finsupp.single_neg, t4t_bar3, simplexFace_pushSimplex, t4_simplexFace_affSimplex]
    have h0 : pushSimplex t4_exp4
        (t4_affSimplex (![0, t4t_z2r p.1, t4t_z2r (p.1 + p.2.1), t4t_z2r (p.1 + p.2.1 + p.2.2)] ∘
          (0 : Fin 4).succAbove)) = t4t_bar2 p.2.1 p.2.2 := by
      have heq : (![0, t4t_z2r p.1, t4t_z2r (p.1 + p.2.1), t4t_z2r (p.1 + p.2.1 + p.2.2)] ∘
          (0 : Fin 4).succAbove) =
          fun j i => ![0, t4t_z2r p.2.1, t4t_z2r (p.2.1 + p.2.2)] j i + (p.1 i : ℝ) := by
        funext j i; (fin_cases j <;> simp [t4t_z2r]) <;> ring
      rw [heq]
      exact t4t_exp4_affSimplex_add_int _ _
    have h1 : pushSimplex t4_exp4
        (t4_affSimplex (![0, t4t_z2r p.1, t4t_z2r (p.1 + p.2.1), t4t_z2r (p.1 + p.2.1 + p.2.2)] ∘
          (1 : Fin 4).succAbove)) = t4t_bar2 (p.1 + p.2.1) p.2.2 := by
      congr 1
    have h2 : pushSimplex t4_exp4
        (t4_affSimplex (![0, t4t_z2r p.1, t4t_z2r (p.1 + p.2.1), t4t_z2r (p.1 + p.2.1 + p.2.2)] ∘
          (2 : Fin 4).succAbove)) = t4t_bar2 p.1 (p.2.1 + p.2.2) := by
      congr 2; funext j; fin_cases j <;> simp [Fin.succAbove, add_assoc]
    have h3 : pushSimplex t4_exp4
        (t4_affSimplex (![0, t4t_z2r p.1, t4t_z2r (p.1 + p.2.1), t4t_z2r (p.1 + p.2.1 + p.2.2)] ∘
          (3 : Fin 4).succAbove)) = t4t_bar2 p.1 p.2.1 := by
      congr 1
    rw [h0, h1, h2, h3]
    abel

lemma t4t_int_vchain_to_bar2 (w : VChain (Fin 4 → ℤ) 2) :
    ∃ z : T4Bar2, pushChain t4_exp4 (t4_realize (vmap t4t_z2r w)) = t4t_realizeBar2 z := by
  let L : VChain (Fin 4 → ℤ) 2 →ₗ[ℚ] T4Bar2 :=
    Finsupp.linearCombination ℚ fun m => Finsupp.single (m 1 - m 0, m 2 - m 1) 1
  refine ⟨L w, ?_⟩
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single m q =>
    rw [single_eq_smul m q, map_smul, map_smul, map_smul, map_smul, map_smul]
    congr 1
    simp only [vmap_single, t4t_realize_single, pushChain_single, L,
      Finsupp.linearCombination_single, one_smul, t4t_realizeBar2, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single]
    congr 1
    have heq : (t4t_z2r ∘ m) =
        fun j i => ![0, t4t_z2r (m 1 - m 0), t4t_z2r ((m 1 - m 0) + (m 2 - m 1))] j i +
          (m 0 i : ℝ) := by
      funext j i
      fin_cases j <;> (simp [t4t_z2r]; try ring)
    dsimp only [t4t_bar2]
    rw [heq]
    exact t4t_exp4_affSimplex_add_int _ _

noncomputable def t4t_barMap1 (f : (Fin 4 → ℤ) →+ (Fin 4 → ℤ)) : T4Bar1 →ₗ[ℚ] T4Bar1 :=
  Finsupp.lmapDomain ℚ ℚ f

noncomputable def t4t_barMap2 (f : (Fin 4 → ℤ) →+ (Fin 4 → ℤ)) : T4Bar2 →ₗ[ℚ] T4Bar2 :=
  Finsupp.lmapDomain ℚ ℚ (fun p => (f p.1, f p.2))

lemma t4t_barB2_barMap2 (f : (Fin 4 → ℤ) →+ (Fin 4 → ℤ)) (z : T4Bar2) :
    t4t_barB2 (t4t_barMap2 f z) = t4t_barMap1 f (t4t_barB2 z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single p q =>
    rw [single_eq_smul p q, map_smul, map_smul, map_smul, map_smul]
    congr 1
    simp only [t4t_barMap2, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    rw [t4t_barB2, Finsupp.linearCombination_single, one_smul,
      Finsupp.linearCombination_single, one_smul, map_add, map_sub]
    simp only [t4t_barMap1, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, map_add]

noncomputable def t4t_barT (u v : Fin 4 → ℤ) : T4Bar2 :=
  Finsupp.single (u, v) 1 - Finsupp.single (v, u) 1

lemma t4t_barT_self (u : Fin 4 → ℤ) : t4t_barT u u = 0 := by
  simp [t4t_barT]

lemma t4t_barT_skew (u v : Fin 4 → ℤ) : t4t_barT u v = - t4t_barT v u := by
  simp [t4t_barT]

lemma t4t_barT_add_left (a b c : Fin 4 → ℤ) :
    t4t_barT (a + b) c - t4t_barT a c - t4t_barT b c =
      t4t_barB3 (- (Finsupp.single (a, b, c) 1 - Finsupp.single (a, c, b) 1 +
        Finsupp.single (c, a, b) 1)) := by
  simp only [t4t_barB3, t4t_barT, map_neg, map_add, map_sub, Finsupp.linearCombination_single,
    one_smul]
  have h1 : a + c = c + a := add_comm a c
  have h2 : b + c = c + b := add_comm b c
  rw [h1, h2]
  abel

lemma t4t_ez_prism (p q : (Fin 4 → ℤ) →+ (Fin 4 → ℤ)) (hpq : ∀ x, p x + q x = x)
    (z : T4Bar2) (hz : t4t_barB2 z = 0) :
    ∃ b : T4Bar3,
      z - t4t_barMap2 p z - t4t_barMap2 q z -
        (Finsupp.linearCombination ℚ (fun r : (Fin 4 → ℤ) × (Fin 4 → ℤ) =>
          t4t_barT (q r.1) (p r.2))) z = t4t_barB3 b := by
  let K : T4Bar2 →ₗ[ℚ] T4Bar3 := Finsupp.linearCombination ℚ fun r =>
    - Finsupp.single (p r.1, q r.1, r.2) 1 +
      Finsupp.single (p r.1, p r.2, q r.1 + q r.2) 1 +
      Finsupp.single (q r.1, p r.2, q r.2) 1 -
      Finsupp.single (p r.2, q r.1, q r.2) 1
  let h₁ : T4Bar1 →ₗ[ℚ] T4Bar2 := Finsupp.linearCombination ℚ fun u =>
    Finsupp.single (p u, q u) 1
  have hK : ∀ w : T4Bar2,
      t4t_barB3 (K w) = w - t4t_barMap2 p w - t4t_barMap2 q w -
        (Finsupp.linearCombination ℚ (fun r : (Fin 4 → ℤ) × (Fin 4 → ℤ) =>
          t4t_barT (q r.1) (p r.2)) w) + h₁ (t4t_barB2 w) := by
    intro w
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb =>
      simp only [map_add, ha, hb]
      abel
    | single r s =>
      rw [single_eq_smul r s, map_smul, map_smul, map_smul, map_smul, map_smul, map_smul, map_smul,
        ← smul_sub, ← smul_sub, ← smul_sub, ← smul_add]
      congr 1
      dsimp only [K, h₁, t4t_barMap2, t4t_barB2, t4t_barT]
      simp only [Finsupp.linearCombination_single, one_smul, Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_single]
      simp only [map_add, map_sub, map_neg, Finsupp.linearCombination_single, one_smul, t4t_barB3]
      have hx : p r.1 + q r.1 = r.1 := hpq r.1
      have hy : p r.2 + q r.2 = r.2 := hpq r.2
      have h1 : p r.2 + (q r.1 + q r.2) = q r.1 + r.2 := by
        calc
          p r.2 + (q r.1 + q r.2) = q r.1 + (p r.2 + q r.2) := by abel
          _ = q r.1 + r.2 := by rw [hy]
      have h2 : q r.1 + p r.2 = p r.2 + q r.1 := add_comm _ _
      rw [hx, hy, h1, h2]
      abel
  refine ⟨K z, ?_⟩
  have hKz := hK z
  rw [hz, map_zero, add_zero] at hKz
  exact hKz.symm

/-! ### 4c. 1D Z-Bar Cycle Nullity and Cross-Term Bilinearity -/

abbrev T4Z1 := ℤ →₀ ℚ
abbrev T4Z2 := (ℤ × ℤ) →₀ ℚ
abbrev T4Z3 := (ℤ × ℤ × ℤ) →₀ ℚ

noncomputable def t4t_zb2 : T4Z2 →ₗ[ℚ] T4Z1 :=
  Finsupp.linearCombination ℚ fun p =>
    Finsupp.single p.2 1 - Finsupp.single (p.1 + p.2) 1 + Finsupp.single p.1 1

noncomputable def t4t_zb3 : T4Z3 →ₗ[ℚ] T4Z2 :=
  Finsupp.linearCombination ℚ fun p =>
    Finsupp.single (p.2.1, p.2.2) 1 - Finsupp.single (p.1 + p.2.1, p.2.2) 1 +
      Finsupp.single (p.1, p.2.1 + p.2.2) 1 - Finsupp.single (p.1, p.2.1) 1

lemma t4t_z2_reduce_single : ∀ (n : ℕ) (a b : ℤ), b.natAbs ≤ n →
    ∃ (B : T4Z3) (z' : T4Z2), (∀ p ∈ z'.support, p = (0, 0) ∨ p.2 = 1) ∧
      Finsupp.single (a, b) 1 - z' = t4t_zb3 B
  | 0, a, b, hb => by
    have hb0 : b = 0 := Int.natAbs_eq_zero.mp (Nat.le_zero.mp hb)
    subst hb0
    refine ⟨- Finsupp.single (a, 0, 0) 1, Finsupp.single (0, 0) 1, ?_, ?_⟩
    · intro p hp
      have hp' := Finsupp.mem_support_iff.mp hp
      rw [Finsupp.single_apply] at hp'
      split_ifs at hp' with heq
      · exact Or.inl heq.symm
      · simp at hp'
    · simp [t4t_zb3]
  | n + 1, a, b, hb => by
    rcases lt_trichotomy b 0 with hneg | rfl | hpos
    · have hb' : (b + 1).natAbs ≤ n := by omega
      obtain ⟨B, z', hz', hrel⟩ := t4t_z2_reduce_single n a (b + 1) hb'
      refine ⟨B - Finsupp.single (a, b, 1) 1, z' + Finsupp.single (b, 1) 1 - Finsupp.single (a + b, 1) 1,
        ?_, ?_⟩
      · intro p hp
        have hsub := Finset.mem_union.mp (Finsupp.support_sub hp)
        rcases hsub with h1 | h2
        · rcases Finset.mem_union.mp (Finsupp.support_add h1) with h1a | h1b
          · exact hz' p h1a
          · right
            have hmem := Finsupp.mem_support_iff.mp h1b
            rw [Finsupp.single_apply] at hmem
            split_ifs at hmem with heq
            · rw [← heq]
            · simp at hmem
        · right
          have hmem := Finsupp.mem_support_iff.mp h2
          rw [Finsupp.single_apply] at hmem
          split_ifs at hmem with heq
          · rw [← heq]
          · simp at hmem
      · have hb3 : t4t_zb3 (Finsupp.single (a, b, 1) 1) =
            Finsupp.single (b, 1) 1 - Finsupp.single (a + b, 1) 1 +
              Finsupp.single (a, b + 1) 1 - Finsupp.single (a, b) 1 := by
          simp [t4t_zb3]
        rw [map_sub, ← hrel, hb3]
        abel
    · exact t4t_z2_reduce_single 0 a 0 (by simp)
    · have hb' : (b - 1).natAbs ≤ n := by omega
      obtain ⟨B, z', hz', hrel⟩ := t4t_z2_reduce_single n a (b - 1) hb'
      refine ⟨B + Finsupp.single (a, b - 1, 1) 1,
        z' + Finsupp.single (a + (b - 1), 1) 1 - Finsupp.single (b - 1, 1) 1, ?_, ?_⟩
      · intro p hp
        rcases Finset.mem_union.mp (Finsupp.support_sub hp) with h1 | h2
        · rcases Finset.mem_union.mp (Finsupp.support_add h1) with h1a | h1b
          · exact hz' p h1a
          · right
            have hmem := Finsupp.mem_support_iff.mp h1b
            rw [Finsupp.single_apply] at hmem
            split_ifs at hmem with heq
            · rw [← heq]
            · simp at hmem
        · right
          have hmem := Finsupp.mem_support_iff.mp h2
          rw [Finsupp.single_apply] at hmem
          split_ifs at hmem with heq
          · rw [← heq]
          · simp at hmem
      · have hb3 : t4t_zb3 (Finsupp.single (a, b - 1, 1) 1) =
            Finsupp.single (b - 1, 1) 1 - Finsupp.single (a + (b - 1), 1) 1 +
              Finsupp.single (a, b) 1 - Finsupp.single (a, b - 1) 1 := by
          simp [t4t_zb3, sub_add_cancel]
        rw [map_add, ← hrel, hb3]
        abel

lemma t4t_zb2_zb3 (B : T4Z3) : t4t_zb2 (t4t_zb3 B) = 0 := by
  induction B using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]
  | single p q =>
    rw [single_eq_smul p q, map_smul, map_smul]
    convert smul_zero q
    simp [t4t_zb3, t4t_zb2, add_assoc]
    abel

lemma t4t_z2_reduce_chain (w : T4Z2) :
    ∃ (B₁ : T4Z3) (z' : T4Z2), (∀ p ∈ z'.support, p = (0, 0) ∨ p.2 = 1) ∧ w - z' = t4t_zb3 B₁ := by
  induction w using Finsupp.induction_linear with
  | zero => exact ⟨0, 0, fun _ h => by simp at h, by simp⟩
  | add x y hx hy =>
    obtain ⟨Bx, zx, hzx, hrx⟩ := hx
    obtain ⟨By, zy, hzy, hry⟩ := hy
    refine ⟨Bx + By, zx + zy, ?_, ?_⟩
    · intro p hp
      rcases Finset.mem_union.mp (Finsupp.support_add hp) with h1 | h2
      · exact hzx p h1
      · exact hzy p h2
    · rw [map_add, ← hrx, ← hry]; abel
  | single p q =>
    obtain ⟨B, z', hz', hr⟩ := t4t_z2_reduce_single p.2.natAbs p.1 p.2 le_rfl
    refine ⟨q • B, q • z', ?_, ?_⟩
    · intro r hr'
      exact hz' r (Finsupp.support_smul hr')
    · rw [single_eq_smul p q, map_smul, ← hr, smul_sub]

lemma t4t_z2_cycle_null (z : T4Z2) (hz : t4t_zb2 z = 0) : ∃ B : T4Z3, z = t4t_zb3 B := by
  obtain ⟨B₁, z', hz', hrel⟩ := t4t_z2_reduce_chain z
  have hz'C : t4t_zb2 z' = 0 := by
    have h1 : t4t_zb2 (z - z') = t4t_zb2 (t4t_zb3 B₁) := congrArg t4t_zb2 hrel
    rw [map_sub, hz, zero_sub, t4t_zb2_zb3, neg_eq_zero] at h1
    exact h1
  have hno_pos : ∀ p ∈ z'.support, p.2 = 1 → ¬ (0 < p.1) := by
    by_contra h
    push Not at h
    let S := z'.support.filter (fun p : ℤ × ℤ => 0 < p.1 ∧ p.2 = 1)
    have hSne : S.Nonempty := by
      obtain ⟨p, hp, hp2, hp1⟩ := h
      exact ⟨p, Finset.mem_filter.mpr ⟨hp, hp1, hp2⟩⟩
    obtain ⟨pM, hpM, hmax⟩ := S.exists_max_image Prod.fst hSne
    have hpM_f := Finset.mem_filter.mp hpM
    have h0 : (t4t_zb2 z') (pM.1 + 1) = 0 := by rw [hz'C]; simp
    have heval : (t4t_zb2 z') (pM.1 + 1) = - z' pM := by
      conv_lhs => rw [← Finsupp.sum_single z', Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
      have hterm : ∀ p ∈ z'.support,
          (t4t_zb2 (Finsupp.single p (z' p))) (pM.1 + 1) =
            if p = pM then - z' pM else 0 := by
        intro p hp
        rw [single_eq_smul p (z' p), map_smul, Finsupp.smul_apply, smul_eq_mul]
        dsimp only [t4t_zb2]
        rw [Finsupp.linearCombination_single, one_smul]
        simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_apply]
        rcases hz' p hp with rfl | hp2
        · have h1 : (0 : ℤ) ≠ pM.1 + 1 := by omega
          have hne0 : ((0 : ℤ), (0 : ℤ)) ≠ pM := by
            intro he; rw [← he] at hpM_f; omega
          simp [h1, hne0]
        · have hne1 : p.2 ≠ pM.1 + 1 := by omega
          have hne3 : p.1 ≠ pM.1 + 1 := by
            intro heq
            have hmem : p ∈ S := Finset.mem_filter.mpr ⟨hp, by omega, hp2⟩
            have := hmax p hmem
            omega
          simp only [hne1, ↓reduceIte, hne3, add_zero]
          by_cases heqp : p = pM
          · subst heqp
            simp [hp2]
          · have hne2 : p.1 + p.2 ≠ pM.1 + 1 := by
              intro heq
              apply heqp
              ext <;> omega
            simp [hne2, heqp]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', if_pos hpM_f.1]
    rw [heval] at h0
    have hne : z' pM ≠ 0 := Finsupp.mem_support_iff.mp hpM_f.1
    exact hne (neg_eq_zero.mp h0)
  have hno_neg : ∀ p ∈ z'.support, p.2 = 1 → ¬ (p.1 < 0) := by
    by_contra h
    push Not at h
    let S := z'.support.filter (fun p : ℤ × ℤ => p.1 < 0 ∧ p.2 = 1)
    have hSne : S.Nonempty := by
      obtain ⟨p, hp, hp2, hp1⟩ := h
      exact ⟨p, Finset.mem_filter.mpr ⟨hp, hp1, hp2⟩⟩
    obtain ⟨pm, hpm, hmin⟩ := S.exists_min_image Prod.fst hSne
    have hpm_f := Finset.mem_filter.mp hpm
    have h0 : (t4t_zb2 z') pm.1 = 0 := by rw [hz'C]; simp
    have heval : (t4t_zb2 z') pm.1 = z' pm := by
      conv_lhs => rw [← Finsupp.sum_single z', Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
      have hterm : ∀ p ∈ z'.support,
          (t4t_zb2 (Finsupp.single p (z' p))) pm.1 =
            if p = pm then z' pm else 0 := by
        intro p hp
        rw [single_eq_smul p (z' p), map_smul, Finsupp.smul_apply, smul_eq_mul]
        dsimp only [t4t_zb2]
        rw [Finsupp.linearCombination_single, one_smul]
        simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_apply]
        rcases hz' p hp with rfl | hp2
        · have h1 : (0 : ℤ) ≠ pm.1 := by omega
          have hne0 : ((0 : ℤ), (0 : ℤ)) ≠ pm := by
            intro he; rw [← he] at hpm_f; omega
          simp [h1, hne0]
        · have hne1 : p.2 ≠ pm.1 := by omega
          have hne2 : p.1 + p.2 ≠ pm.1 := by
            intro heq
            have hmem : p ∈ S := Finset.mem_filter.mpr ⟨hp, by omega, hp2⟩
            have := hmin p hmem
            omega
          simp only [hne1, ↓reduceIte, hne2, zero_sub, neg_zero, zero_add]
          by_cases heqp : p = pm
          · subst heqp; simp
          · have hne3 : p.1 ≠ pm.1 := by
              intro heq; apply heqp; ext <;> omega
            simp [hne3, heqp]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', if_pos hpm_f.1]
    rw [heval] at h0
    exact Finsupp.mem_support_iff.mp hpm_f.1 h0
  have hsub01 : ∀ p ∈ z'.support, p = (0, 0) ∨ p = (0, 1) := by
    intro p hp
    rcases hz' p hp with h00 | hp2
    · exact Or.inl h00
    · right
      have h1 := hno_pos p hp hp2
      have h2 := hno_neg p hp hp2
      ext <;> omega
  have hz'_eq : z' = z' (0, 0) • Finsupp.single ((0 : ℤ), (0 : ℤ)) 1 +
      z' (0, 1) • Finsupp.single ((0 : ℤ), (1 : ℤ)) 1 := by
    ext p
    simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
    by_cases hp : p ∈ z'.support
    · rcases hsub01 p hp with rfl | rfl <;> simp
    · have hp0 : z' p = 0 := by
        by_contra hne
        exact hp (Finsupp.mem_support_iff.mpr hne)
      rw [hp0]
      by_cases h00 : (0, 0) = p <;> by_cases h01 : (0, 1) = p <;> simp_all
  have h01_diff : Finsupp.single ((0 : ℤ), (1 : ℤ)) 1 - Finsupp.single ((0 : ℤ), (0 : ℤ)) 1 =
      t4t_zb3 (Finsupp.single (0, 0, 1) 1) := by
    simp [t4t_zb3]
  have hz'0 : z' (0, 0) + z' (0, 1) = 0 := by
    have hbd : t4t_zb2 (z' (0, 0) • Finsupp.single ((0 : ℤ), (0 : ℤ)) 1 +
        z' (0, 1) • Finsupp.single ((0 : ℤ), (1 : ℤ)) 1) = 0 := by
      rw [← hz'_eq]; exact hz'C
    have h0 := congrArg (fun f : T4Z1 => f 0) hbd
    simp [t4t_zb2] at h0
    linarith
  have hz'_eq2 : z' = z' (0, 1) • (Finsupp.single ((0 : ℤ), (1 : ℤ)) 1 -
      Finsupp.single ((0 : ℤ), (0 : ℤ)) 1) := by
    rw [hz'_eq]
    have hneg : z' (0, 0) = - z' (0, 1) := by linarith
    rw [hneg]
    ext p
    simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.single_apply,
      smul_eq_mul]
    by_cases h00 : (0, 0) = p
    · subst h00
      have hne : ((0 : ℤ), (1 : ℤ)) ≠ (0, 0) := by intro h; cases h
      simp [hne]
    · by_cases h01 : (0, 1) = p
      · subst h01
        simp [h00]
      · simp [h00, h01]
  rw [hz'_eq2, h01_diff, ← map_smul] at hrel
  refine ⟨B₁ + z' (0, 1) • Finsupp.single (0, 0, 1) 1, ?_⟩
  rw [map_add, ← hrel]
  abel

lemma t4t_1d_cycle_null (k : Fin 4) (z : T4Bar2) (hz : t4t_barB2 z = 0)
    (hsupp : ∀ p ∈ z.support, ∀ j ≠ k, p.1 j = 0 ∧ p.2 j = 0) :
    ∃ b : T4Bar3, z = t4t_barB3 b := by
  let ι : ℤ →+ Fin 4 → ℤ :=
    { toFun := fun n j => if j = k then n else 0
      map_zero' := by funext j; simp
      map_add' := fun x y => by
        funext j
        by_cases hjk : j = k <;> simp [hjk] }
  let map2 : T4Z2 →ₗ[ℚ] T4Bar2 := Finsupp.lmapDomain ℚ ℚ (fun p => (ι p.1, ι p.2))
  let map3 : T4Z3 →ₗ[ℚ] T4Bar3 := Finsupp.lmapDomain ℚ ℚ (fun p => (ι p.1, ι p.2.1, ι p.2.2))
  let map1 : T4Z1 →ₗ[ℚ] T4Bar1 := Finsupp.lmapDomain ℚ ℚ ι
  let z₁ : T4Z2 := ∑ p ∈ z.support, Finsupp.single (p.1 k, p.2 k) (z p)
  have hz_eq : z = map2 z₁ := by
    dsimp only [z₁]
    rw [map_sum]
    conv_lhs => rw [← Finsupp.sum_single z, Finsupp.sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    simp only [map2, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    congr 1
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
    · by_cases hjk : j = k
      · subst hjk; dsimp [ι]; simp
      · dsimp [ι]; simp [hjk, (hsupp p hp j hjk).1]
    · by_cases hjk : j = k
      · subst hjk; dsimp [ι]; simp
      · dsimp [ι]; simp [hjk, (hsupp p hp j hjk).2]
  have h1 : t4t_barB2 (map2 z₁) = map1 (t4t_zb2 z₁) := by
    clear hz hz_eq hsupp
    induction z₁ using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | single p q =>
      rw [single_eq_smul p q, map_smul, map_smul, map_smul, map_smul]
      congr 1
      simp only [map2, map1, t4t_barB2, t4t_zb2, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
        Finsupp.linearCombination_single, one_smul, map_add, map_sub]
  have h3 : ∀ B : T4Z3, t4t_barB3 (map3 B) = map2 (t4t_zb3 B) := by
    intro B
    clear hz hz_eq hsupp
    induction B using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | single p q =>
      rw [single_eq_smul p q, map_smul, map_smul, map_smul, map_smul]
      congr 1
      simp only [map3, map2, t4t_barB3, t4t_zb3, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
        Finsupp.linearCombination_single, one_smul, map_add, map_sub]
  have hι_inj : Function.Injective ι := by
    intro a b h
    have := congrFun h k
    simpa [ι] using this
  have hz₁_cyc : t4t_zb2 z₁ = 0 := by
    apply Finsupp.mapDomain_injective hι_inj
    change map1 (t4t_zb2 z₁) = map1 0
    rw [← h1, ← hz_eq, hz, map_zero]
  obtain ⟨B, hB⟩ := t4t_z2_cycle_null z₁ hz₁_cyc
  refine ⟨map3 B, ?_⟩
  rw [h3, ← hB, ← hz_eq]

lemma t4t_barT_zero_left (c : Fin 4 → ℤ) :
    ∃ b : T4Bar3, t4t_barT 0 c = t4t_barB3 b := by
  have h := t4t_barT_add_left 0 0 c
  rw [zero_add] at h
  have h' : t4t_barT 0 c = - t4t_barB3 (- (Finsupp.single (0, 0, c) 1 -
      Finsupp.single (0, c, 0) 1 + Finsupp.single (c, 0, 0) 1)) := by
    calc
      t4t_barT 0 c = - (t4t_barT 0 c - t4t_barT 0 c - t4t_barT 0 c) := by abel
      _ = _ := by rw [h]
  rw [h', ← map_neg]
  exact ⟨_, rfl⟩

lemma t4t_barT_neg_left (a c : Fin 4 → ℤ) :
    ∃ b : T4Bar3, t4t_barT (-a) c + t4t_barT a c = t4t_barB3 b := by
  have h := t4t_barT_add_left a (-a) c
  rw [add_neg_cancel] at h
  obtain ⟨b0, hb0⟩ := t4t_barT_zero_left c
  refine ⟨b0 - (- (Finsupp.single (a, -a, c) 1 - Finsupp.single (a, c, -a) 1 +
    Finsupp.single (c, a, -a) 1)), ?_⟩
  rw [map_sub, ← hb0, ← h]
  abel

lemma t4t_barT_smul_left (n : ℤ) (a c : Fin 4 → ℤ) :
    ∃ b : T4Bar3, t4t_barT (n • a) c - (n : ℚ) • t4t_barT a c = t4t_barB3 b := by
  have hnat : ∀ m : ℕ, ∃ b : T4Bar3,
      t4t_barT ((m : ℤ) • a) c - ((m : ℤ) : ℚ) • t4t_barT a c = t4t_barB3 b := by
    intro m
    induction m with
    | zero =>
      simpa using t4t_barT_zero_left c
    | succ m ih =>
      obtain ⟨bm, hbm⟩ := ih
      have hadd := t4t_barT_add_left ((m : ℤ) • a) a c
      have hsm : ((m + 1 : ℕ) : ℤ) • a = (m : ℤ) • a + a := by
        rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
      have hqm : (((m + 1 : ℕ) : ℤ) : ℚ) • t4t_barT a c =
          ((m : ℤ) : ℚ) • t4t_barT a c + t4t_barT a c := by
        push_cast; rw [add_smul, one_smul]
      rw [hsm, hqm]
      refine ⟨bm + (- (Finsupp.single ((m : ℤ) • a, a, c) 1 -
        Finsupp.single ((m : ℤ) • a, c, a) 1 + Finsupp.single (c, (m : ℤ) • a, a) 1)), ?_⟩
      rw [map_add, ← hbm, ← hadd]
      abel
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · exact hnat m
  · obtain ⟨bm, hbm⟩ := hnat m
    obtain ⟨bneg, hbneg⟩ := t4t_barT_neg_left ((m : ℤ) • a) c
    have hsm : (-(m : ℤ)) • a = -((m : ℤ) • a) := neg_smul _ _
    have hqm : ((-(m : ℤ) : ℤ) : ℚ) • t4t_barT a c = -(((m : ℤ) : ℚ) • t4t_barT a c) := by
      push_cast; rw [neg_smul]
    rw [hsm, hqm]
    refine ⟨bneg - bm, ?_⟩
    rw [map_sub, ← hbneg, ← hbm]
    abel

lemma t4t_barT_split_left (x y : Fin 4 → ℤ) :
    ∃ b : T4Bar3,
      t4t_barT x y - ∑ i : Fin 4, (x i : ℚ) • t4t_barT (Pi.single i 1) y = t4t_barB3 b := by
  let e0 : Fin 4 → ℤ := Pi.single (0 : Fin 4) (1 : ℤ)
  let e1 : Fin 4 → ℤ := Pi.single (1 : Fin 4) (1 : ℤ)
  let e2 : Fin 4 → ℤ := Pi.single (2 : Fin 4) (1 : ℤ)
  let e3 : Fin 4 → ℤ := Pi.single (3 : Fin 4) (1 : ℤ)
  have hdecomp : x = ((x 0 • e0 + x 1 • e1) + x 2 • e2) + x 3 • e3 := by
    funext i; fin_cases i <;> simp [e0, e1, e2, e3]
  obtain ⟨b0, hb0⟩ := t4t_barT_smul_left (x 0) e0 y
  obtain ⟨b1, hb1⟩ := t4t_barT_smul_left (x 1) e1 y
  obtain ⟨b2, hb2⟩ := t4t_barT_smul_left (x 2) e2 y
  obtain ⟨b3, hb3⟩ := t4t_barT_smul_left (x 3) e3 y
  let k01 : T4Bar3 := - (Finsupp.single (x 0 • e0, x 1 • e1, y) 1 -
    Finsupp.single (x 0 • e0, y, x 1 • e1) 1 +
    Finsupp.single (y, x 0 • e0, x 1 • e1) 1)
  let k012 : T4Bar3 := - (Finsupp.single (x 0 • e0 + x 1 • e1, x 2 • e2, y) 1 -
    Finsupp.single (x 0 • e0 + x 1 • e1, y, x 2 • e2) 1 +
    Finsupp.single (y, x 0 • e0 + x 1 • e1, x 2 • e2) 1)
  let k0123 : T4Bar3 := - (Finsupp.single ((x 0 • e0 + x 1 • e1) + x 2 • e2, x 3 • e3, y) 1 -
    Finsupp.single ((x 0 • e0 + x 1 • e1) + x 2 • e2, y, x 3 • e3) 1 +
    Finsupp.single (y, (x 0 • e0 + x 1 • e1) + x 2 • e2, x 3 • e3) 1)
  have h01 : t4t_barT (x 0 • e0 + x 1 • e1) y - t4t_barT (x 0 • e0) y - t4t_barT (x 1 • e1) y =
      t4t_barB3 k01 :=
    t4t_barT_add_left _ _ _
  have h012 : t4t_barT ((x 0 • e0 + x 1 • e1) + x 2 • e2) y -
      t4t_barT (x 0 • e0 + x 1 • e1) y - t4t_barT (x 2 • e2) y = t4t_barB3 k012 :=
    t4t_barT_add_left _ _ _
  have h0123 : t4t_barT (((x 0 • e0 + x 1 • e1) + x 2 • e2) + x 3 • e3) y -
      t4t_barT ((x 0 • e0 + x 1 • e1) + x 2 • e2) y - t4t_barT (x 3 • e3) y = t4t_barB3 k0123 :=
    t4t_barT_add_left _ _ _
  rw [← hdecomp] at h0123
  refine ⟨b0 + b1 + b2 + b3 + k01 + k012 + k0123, ?_⟩
  rw [Fin.sum_univ_four, map_add, map_add, map_add, map_add, map_add, map_add,
    ← hb0, ← hb1, ← hb2, ← hb3, ← h01, ← h012, ← h0123]
  change t4t_barT x y - ((x 0 : ℚ) • t4t_barT e0 y + (x 1 : ℚ) • t4t_barT e1 y +
    (x 2 : ℚ) • t4t_barT e2 y + (x 3 : ℚ) • t4t_barT e3 y) = _
  abel

lemma t4t_barT_bilinear (u v : Fin 4 → ℤ) :
    ∃ (q : Fin 4 → Fin 4 → ℚ) (b : T4Bar3),
      t4t_barT u v - ∑ a : Fin 4, ∑ c : Fin 4,
        (if a < c then q a c • t4t_barT (Pi.single a 1) (Pi.single c 1) else 0) = t4t_barB3 b := by
  obtain ⟨bu, hbu⟩ := t4t_barT_split_left u v
  have hcoord : ∀ i : Fin 4, ∃ bi : T4Bar3,
      t4t_barT (Pi.single i 1) v -
        ∑ j : Fin 4, (-(v j : ℚ)) • t4t_barT (Pi.single j 1) (Pi.single i 1) = t4t_barB3 bi := by
    intro i
    obtain ⟨bi, hbi⟩ := t4t_barT_split_left v (Pi.single i 1)
    refine ⟨-bi, ?_⟩
    rw [map_neg, ← hbi, t4t_barT_skew (Pi.single i 1) v]
    simp only [neg_smul, Finset.sum_neg_distrib]
    abel
  choose bi hbi using hcoord
  let T : Fin 4 → Fin 4 → T4Bar2 := fun a c => t4t_barT (Pi.single a 1) (Pi.single c 1)
  have h1 : t4t_barT u v - ∑ i : Fin 4, ∑ j : Fin 4, ((u i : ℚ) * (v j : ℚ)) • T i j =
      t4t_barB3 (bu + ∑ i : Fin 4, (u i : ℚ) • bi i) := by
    rw [map_add, map_sum]
    simp_rw [map_smul]
    have hbi' : ∑ i : Fin 4, (u i : ℚ) • t4t_barB3 (bi i) =
        ∑ i : Fin 4, (u i : ℚ) • t4t_barT (Pi.single i 1) v -
          ∑ i : Fin 4, (u i : ℚ) • ∑ j : Fin 4, (-(v j : ℚ)) • T j i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hbi i, smul_sub]
    rw [hbi', ← hbu]
    have hswap : ∑ i : Fin 4, (u i : ℚ) • ∑ j : Fin 4, (-(v j : ℚ)) • T j i =
        ∑ i : Fin 4, ∑ j : Fin 4, ((u i : ℚ) * (v j : ℚ)) • T i j := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsk : T j i = - T i j := t4t_barT_skew _ _
      simp only [hsk, smul_neg, neg_smul, neg_neg, smul_smul]
    rw [hswap]
    abel
  let q : Fin 4 → Fin 4 → ℚ := fun a c => (u a : ℚ) * (v c : ℚ) - (u c : ℚ) * (v a : ℚ)
  have h2 : ∑ i : Fin 4, ∑ j : Fin 4, ((u i : ℚ) * (v j : ℚ)) • T i j =
      ∑ a : Fin 4, ∑ c : Fin 4, (if a < c then q a c • T a c else 0) := by
    simp only [Fin.sum_univ_four]
    have h00 : T 0 0 = 0 := t4t_barT_self _
    have h11 : T 1 1 = 0 := t4t_barT_self _
    have h22 : T 2 2 = 0 := t4t_barT_self _
    have h33 : T 3 3 = 0 := t4t_barT_self _
    have h10 : T 1 0 = - T 0 1 := t4t_barT_skew _ _
    have h20 : T 2 0 = - T 0 2 := t4t_barT_skew _ _
    have h30 : T 3 0 = - T 0 3 := t4t_barT_skew _ _
    have h21 : T 2 1 = - T 1 2 := t4t_barT_skew _ _
    have h31 : T 3 1 = - T 1 3 := t4t_barT_skew _ _
    have h32 : T 3 2 = - T 2 3 := t4t_barT_skew _ _
    simp only [h00, h11, h22, h33, h10, h20, h30, h21, h31, h32, smul_zero, smul_neg, sub_smul,
      q, Fin.lt_def, Fin.isValue]
    have hlt01 : (0 : Fin 4).val < (1 : Fin 4).val := by omega
    have hlt02 : (0 : Fin 4).val < (2 : Fin 4).val := by omega
    have hlt03 : (0 : Fin 4).val < (3 : Fin 4).val := by omega
    have hlt12 : (1 : Fin 4).val < (2 : Fin 4).val := by omega
    have hlt13 : (1 : Fin 4).val < (3 : Fin 4).val := by omega
    have hlt23 : (2 : Fin 4).val < (3 : Fin 4).val := by omega
    have hn10 : ¬ (1 : Fin 4).val < (0 : Fin 4).val := by omega
    have hn20 : ¬ (2 : Fin 4).val < (0 : Fin 4).val := by omega
    have hn30 : ¬ (3 : Fin 4).val < (0 : Fin 4).val := by omega
    have hn21 : ¬ (2 : Fin 4).val < (1 : Fin 4).val := by omega
    have hn31 : ¬ (3 : Fin 4).val < (1 : Fin 4).val := by omega
    have hn32 : ¬ (3 : Fin 4).val < (2 : Fin 4).val := by omega
    simp only [lt_self_iff_false, hlt01, hlt02, hlt03, hlt12, hlt13, hlt23,
      hn10, hn20, hn30, hn21, hn31, hn32, ↓reduceIte]
    abel
  rw [h2] at h1
  exact ⟨q, _, h1⟩

lemma t4t_cross_sum_span (z : T4Bar2) (f g : (Fin 4 → ℤ) → (Fin 4 → ℤ)) :
    ∃ (q : Fin 4 → Fin 4 → ℚ) (b : T4Bar3),
      (Finsupp.linearCombination ℚ fun r : (Fin 4 → ℤ) × (Fin 4 → ℤ) =>
          t4t_barT (f r.1) (g r.2)) z -
        ∑ a : Fin 4, ∑ c : Fin 4,
          (if a < c then q a c • t4t_barT (Pi.single a 1) (Pi.single c 1) else 0) =
        t4t_barB3 b := by
  induction z using Finsupp.induction_linear with
  | zero =>
    refine ⟨0, 0, ?_⟩
    simp
  | add x y hx hy =>
    obtain ⟨qx, bx, hbx⟩ := hx
    obtain ⟨qy, by_, hby⟩ := hy
    refine ⟨fun a c => qx a c + qy a c, bx + by_, ?_⟩
    rw [map_add, map_add, ← hbx, ← hby]
    have hsum : ∑ a : Fin 4, ∑ c : Fin 4,
          (if a < c then (qx a c + qy a c) • t4t_barT (Pi.single a 1) (Pi.single c 1) else 0) =
        (∑ a : Fin 4, ∑ c : Fin 4,
          (if a < c then qx a c • t4t_barT (Pi.single a 1) (Pi.single c 1) else 0)) +
        (∑ a : Fin 4, ∑ c : Fin 4,
          (if a < c then qy a c • t4t_barT (Pi.single a 1) (Pi.single c 1) else 0)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      split_ifs <;> simp [add_smul]
    rw [hsum]
    abel
  | single r s =>
    obtain ⟨q, b, hb⟩ := t4t_barT_bilinear (f r.1) (g r.2)
    refine ⟨fun a c => s * q a c, s • b, ?_⟩
    rw [single_eq_smul r s, map_smul, map_smul, Finsupp.linearCombination_single, one_smul, ← hb,
      smul_sub]
    congr 1
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs <;> simp [smul_smul]

lemma t4t_bar2_span (z : T4Bar2) (hz : t4t_barB2 z = 0) :
    ∃ (q : Fin 4 → Fin 4 → ℚ) (b : T4Bar3),
      z - ∑ a : Fin 4, ∑ c : Fin 4,
        (if a < c then q a c • t4t_barT (Pi.single a 1) (Pi.single c 1) else 0) = t4t_barB3 b := by
  let pRest : ℕ → ((Fin 4 → ℤ) →+ (Fin 4 → ℤ)) := fun n =>
    { toFun := fun x i => if n ≤ i.val then x i else 0
      map_zero' := by funext i; simp
      map_add' := fun x y => by funext i; simp only [Pi.add_apply]; split_ifs <;> simp }
  let qCoord : Fin 4 → ((Fin 4 → ℤ) →+ (Fin 4 → ℤ)) := fun k =>
    { toFun := fun x i => if i = k then x i else 0
      map_zero' := by funext i; simp
      map_add' := fun x y => by funext i; simp only [Pi.add_apply]; split_ifs <;> simp }
  let pComp : Fin 4 → ((Fin 4 → ℤ) →+ (Fin 4 → ℤ)) := fun k =>
    { toFun := fun x i => if i = k then 0 else x i
      map_zero' := by funext i; simp
      map_add' := fun x y => by funext i; simp only [Pi.add_apply]; split_ifs <;> simp }
  have hstep : ∀ (k : Fin 4) (w : T4Bar2), t4t_barB2 w = 0 →
      ∃ (q : Fin 4 → Fin 4 → ℚ) (b : T4Bar3),
        t4t_barMap2 (pRest k.val) w - t4t_barMap2 (pRest (k.val + 1)) w -
          ∑ a : Fin 4, ∑ c : Fin 4,
            (if a < c then q a c • t4t_barT (Pi.single a 1) (Pi.single c 1) else 0) =
          t4t_barB3 b := by
    intro k w hw
    let wk := t4t_barMap2 (pRest k.val) w
    have hwkC : t4t_barB2 wk = 0 := by
      dsimp only [wk]
      rw [t4t_barB2_barMap2, hw, map_zero]
    have hpq : ∀ x, pComp k x + qCoord k x = x := by
      intro x; funext i; dsimp [pComp, qCoord]; split_ifs <;> simp
    obtain ⟨bEZ, hbEZ⟩ := t4t_ez_prism (pComp k) (qCoord k) hpq wk hwkC
    have hpComp_eq : t4t_barMap2 (pComp k) wk = t4t_barMap2 (pRest (k.val + 1)) w := by
      dsimp only [wk]
      clear hwkC hbEZ hw
      induction w using Finsupp.induction_linear with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | single p s =>
        simp only [t4t_barMap2, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
        congr 1
        refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
        · dsimp [pComp, pRest]
          by_cases hik : i = k
          · subst i
            have hnot : ¬ (k.val + 1 ≤ k.val) := by omega
            simp [hnot]
          · have hne : i.val ≠ k.val := fun h => hik (Fin.ext h)
            by_cases hk : k.val ≤ i.val
            · have hk1 : k.val + 1 ≤ i.val := by omega
              simp [hik, hk, hk1]
            · have hnot : ¬ (k.val + 1 ≤ i.val) := by omega
              simp [hik, hk, hnot]
        · dsimp [pComp, pRest]
          by_cases hik : i = k
          · subst i
            have hnot : ¬ (k.val + 1 ≤ k.val) := by omega
            simp [hnot]
          · have hne : i.val ≠ k.val := fun h => hik (Fin.ext h)
            by_cases hk : k.val ≤ i.val
            · have hk1 : k.val + 1 ≤ i.val := by omega
              simp [hik, hk, hk1]
            · have hnot : ¬ (k.val + 1 ≤ i.val) := by omega
              simp [hik, hk, hnot]
    have h1dC : t4t_barB2 (t4t_barMap2 (qCoord k) wk) = 0 := by
      rw [t4t_barB2_barMap2, hwkC, map_zero]
    have h1d_supp : ∀ r ∈ (t4t_barMap2 (qCoord k) wk).support,
        ∀ j ≠ k, r.1 j = 0 ∧ r.2 j = 0 := by
      intro r hr j hj
      dsimp only [t4t_barMap2] at hr
      rw [Finsupp.lmapDomain_apply] at hr
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hr)
      simp [qCoord, hj]
    obtain ⟨b1d, hb1d⟩ := t4t_1d_cycle_null k (t4t_barMap2 (qCoord k) wk) h1dC h1d_supp
    obtain ⟨q, bcross, hbcross⟩ := t4t_cross_sum_span wk (qCoord k) (pComp k)
    refine ⟨q, bEZ + b1d + bcross, ?_⟩
    rw [map_add, map_add, ← hbEZ, ← hb1d, ← hbcross, hpComp_eq]
    abel
  obtain ⟨q0, b0, hb0⟩ := hstep 0 z hz
  obtain ⟨q1, b1, hb1⟩ := hstep 1 z hz
  obtain ⟨q2, b2, hb2⟩ := hstep 2 z hz
  obtain ⟨q3, b3, hb3⟩ := hstep 3 z hz
  have hp0 : t4t_barMap2 (pRest 0) z = z := by
    clear hb0 hb1 hb2 hb3 hz
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single p s =>
      simp only [t4t_barMap2, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
      congr 1
  have hp4 : t4t_barMap2 (pRest 4) z = 0 := by
    have hz4C : t4t_barB2 (t4t_barMap2 (pRest 4) z) = 0 := by
      rw [t4t_barB2_barMap2, hz, map_zero]
    have hsupp : ∀ r ∈ (t4t_barMap2 (pRest 4) z).support, r = (0, 0) := by
      intro r hr
      dsimp only [t4t_barMap2] at hr
      rw [Finsupp.lmapDomain_apply] at hr
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hr)
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
      · have : ¬ (4 ≤ i.val) := by omega
        simp [pRest, this]
      · have : ¬ (4 ≤ i.val) := by omega
        simp [pRest, this]
    have hz4_eq : t4t_barMap2 (pRest 4) z =
        (t4t_barMap2 (pRest 4) z) (0, 0) • Finsupp.single ((0 : Fin 4 → ℤ), (0 : Fin 4 → ℤ)) 1 := by
      ext r
      simp only [Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
      by_cases hr : r ∈ (t4t_barMap2 (pRest 4) z).support
      · rw [hsupp r hr]; simp
      · have hr0 : (t4t_barMap2 (pRest 4) z) r = 0 := by
          by_contra hne; exact hr (Finsupp.mem_support_iff.mpr hne)
        rw [hr0]
        by_cases h00 : (0, 0) = r <;> simp_all
    have hz4_coeff : (t4t_barMap2 (pRest 4) z) (0, 0) = 0 := by
      have h0 := congrArg (fun f : T4Bar1 => f 0) hz4C
      rw [hz4_eq, map_smul] at h0
      simp [t4t_barB2] at h0
      exact h0
    rw [hz4_eq, hz4_coeff, zero_smul]
  refine ⟨fun a c => q0 a c + q1 a c + q2 a c + q3 a c, b0 + b1 + b2 + b3, ?_⟩
  have hsum : ∑ a : Fin 4, ∑ c : Fin 4,
      (if a < c then (q0 a c + q1 a c + q2 a c + q3 a c) • t4t_barT (Pi.single a 1) (Pi.single c 1)
        else 0) =
      (∑ a : Fin 4, ∑ c : Fin 4,
        (if a < c then q0 a c • t4t_barT (Pi.single a 1) (Pi.single c 1) else 0)) +
      (∑ a : Fin 4, ∑ c : Fin 4,
        (if a < c then q1 a c • t4t_barT (Pi.single a 1) (Pi.single c 1) else 0)) +
      (∑ a : Fin 4, ∑ c : Fin 4,
        (if a < c then q2 a c • t4t_barT (Pi.single a 1) (Pi.single c 1) else 0)) +
      (∑ a : Fin 4, ∑ c : Fin 4,
        (if a < c then q3 a c • t4t_barT (Pi.single a 1) (Pi.single c 1) else 0)) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
    split_ifs <;> simp [add_smul, add_assoc]
  rw [hsum, map_add, map_add, map_add, ← hb0, ← hb1, ← hb2, ← hb3]
  change z - _ = (t4t_barMap2 (pRest 0) z - t4t_barMap2 (pRest 1) z - _) +
    (t4t_barMap2 (pRest 1) z - t4t_barMap2 (pRest 2) z - _) +
    (t4t_barMap2 (pRest 2) z - t4t_barMap2 (pRest 3) z - _) +
    (t4t_barMap2 (pRest 3) z - t4t_barMap2 (pRest 4) z - _)
  rw [hp0, hp4]
  abel

lemma t4t_realizeBar2_torus (a b : Fin 4) :
    t4t_realizeBar2 (t4t_barT (Pi.single a 1) (Pi.single b 1)) = t4_torusCycle a b := by
  unfold t4t_barT t4_torusCycle t4_torusR
  simp only [map_sub, t4t_realizeBar2, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    t4t_realize_single, pushChain_single]
  have h1 : t4t_bar2 (Pi.single a (1 : ℤ)) (Pi.single b (1 : ℤ)) =
      pushSimplex t4_exp4
        (t4_affSimplex ![0, (Pi.single a (1 : ℝ) : Fin 4 → ℝ),
          (Pi.single a (1 : ℝ) : Fin 4 → ℝ) + (Pi.single b (1 : ℝ) : Fin 4 → ℝ)]) := by
    unfold t4t_bar2
    have hv : ![0, t4t_z2r (Pi.single a (1 : ℤ)), t4t_z2r (Pi.single a (1 : ℤ) + Pi.single b (1 : ℤ))] =
        ![0, (Pi.single a (1 : ℝ) : Fin 4 → ℝ),
          (Pi.single a (1 : ℝ) : Fin 4 → ℝ) + (Pi.single b (1 : ℝ) : Fin 4 → ℝ)] := by
      funext j i; fin_cases j <;> simp [t4t_z2r, Pi.single_apply]
    rw [hv]
  have h2 : t4t_bar2 (Pi.single b (1 : ℤ)) (Pi.single a (1 : ℤ)) =
      pushSimplex t4_exp4
        (t4_affSimplex ![0, (Pi.single b (1 : ℝ) : Fin 4 → ℝ),
          (Pi.single a (1 : ℝ) : Fin 4 → ℝ) + (Pi.single b (1 : ℝ) : Fin 4 → ℝ)]) := by
    unfold t4t_bar2
    have hv : ![0, t4t_z2r (Pi.single b (1 : ℤ)), t4t_z2r (Pi.single b (1 : ℤ) + Pi.single a (1 : ℤ))] =
        ![0, (Pi.single b (1 : ℝ) : Fin 4 → ℝ),
          (Pi.single a (1 : ℝ) : Fin 4 → ℝ) + (Pi.single b (1 : ℝ) : Fin 4 → ℝ)] := by
      funext j i; fin_cases j <;> simp [t4t_z2r, Pi.single_apply, add_comm]
    rw [hv]
  rw [h1, h2]

theorem t4_torus_h2_span {c : Chain 2 (Fin 4 → ℂ)}
    (hcX : ChainIn t4_T4 c) (hcS : IsSmoothChain c) (hcC : boundary 1 c = 0) :
    ∃ (q : Fin 4 → Fin 4 → ℚ) (B : Chain 3 (Fin 4 → ℂ)),
      ChainIn t4_T4 B ∧ IsSmoothChain B ∧
      boundary 2 B = c - ∑ a : Fin 4, ∑ b : Fin 4, if a < b then q a b • t4_torusCycle a b else 0 := by
  obtain ⟨v, B₁, hB₁X, hB₁S, hB₁bd⟩ := t4t_homotopy_to_affine hcX hcS hcC
  have hvC : boundary 1 (pushChain t4_exp4 (t4_realize v)) = 0 := by
    have hbd2 : boundary 1 (boundary 2 B₁) = 0 := cs_boundary_comp_boundary B₁
    rw [hB₁bd, map_sub, hcC, zero_sub, neg_eq_zero] at hbd2
    exact hbd2
  obtain ⟨w, B₂, hB₂X, hB₂S, hB₂bd⟩ := t4t_floor_homotopy hvC
  obtain ⟨z, hz_eq⟩ := t4t_int_vchain_to_bar2 w
  have hzC : t4t_barB2 z = 0 := by
    apply t4t_realizeBar1_injective
    rw [← t4t_boundary_realizeBar2, ← hz_eq, map_zero]
    have hbd2 : boundary 1 (boundary 2 B₂) = 0 := cs_boundary_comp_boundary B₂
    rw [hB₂bd, map_sub, hvC, zero_sub, neg_eq_zero] at hbd2
    exact hbd2
  obtain ⟨q, b, hb⟩ := t4t_bar2_span z hzC
  let B₃ : Chain 3 (Fin 4 → ℂ) := t4t_realizeBar3 b
  refine ⟨q, B₁ + B₂ + B₃, ?_, ?_, ?_⟩
  · exact p1a_chainIn_add (p1a_chainIn_add hB₁X hB₂X) (t4t_chainIn_realizeBar3 b)
  · exact isSmoothChain_add (isSmoothChain_add hB₁S hB₂S) (t4t_isSmoothChain_realizeBar3 b)
  · have hB₃bd : boundary 2 B₃ = pushChain t4_exp4 (t4_realize (vmap t4t_z2r w)) -
        ∑ a : Fin 4, ∑ d : Fin 4, if a < d then q a d • t4_torusCycle a d else 0 := by
      dsimp only [B₃]
      rw [t4t_boundary_realizeBar3, ← hb, map_sub, ← hz_eq]
      congr 1
      rw [map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      split_ifs
      · rw [map_smul, t4t_realizeBar2_torus]
      · simp
    rw [map_add, map_add, hB₁bd, hB₂bd, hB₃bd]
    abel

/-- Pushforward of `t4_torus_h2_span` along any smooth map `Φ : C(Fin 4 → ℂ, HSpace n)`
sending `t4_T4` into `X`. -/
theorem t4_torus_h2_pushforward {n : ℕ} {X : Set (HSpace n)}
    (Φ : C(Fin 4 → ℂ, HSpace n)) (hΦ_cd : ∀ r : ℕ, ContDiff ℝ r Φ)
    (hΦ_X : Set.MapsTo Φ t4_T4 X)
    {c : Chain 2 (Fin 4 → ℂ)} (hcX : ChainIn t4_T4 c) (hcS : IsSmoothChain c)
    (hcC : boundary 1 c = 0) :
    ∃ (q : Fin 4 → Fin 4 → ℚ) (B : Chain 3 (HSpace n)),
      ChainIn X B ∧ IsSmoothChain B ∧
      boundary 2 B = pushChain Φ c -
        ∑ a : Fin 4, ∑ b : Fin 4, if a < b then q a b • pushChain Φ (t4_torusCycle a b) else 0 := by
  obtain ⟨q, B₀, hB₀X, hB₀S, hB₀bd⟩ := t4_torus_h2_span hcX hcS hcC
  refine ⟨q, pushChain Φ B₀, chainIn_pushChain Φ hΦ_X hB₀X,
    isSmoothChain_pushChain hΦ_cd hB₀S, ?_⟩
  rw [boundary_pushChain, hB₀bd, map_sub, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs
  · exact map_smul _ _ _
  · simp

/-- Arbitrary smooth 2-cycles pushed forward from `t4_T4` into `X` via `Φ` have the same
period against every smooth `2`-form closed along `X` as a rational combination of the six
pushed-forward coordinate 2-tori. -/
theorem t4_torus_h2_period_eq {n : ℕ} {X : Set (HSpace n)}
    (Φ : C(Fin 4 → ℂ, HSpace n)) (hΦ_cd : ∀ r : ℕ, ContDiff ℝ r Φ)
    (hΦ_X : Set.MapsTo Φ t4_T4 X)
    {ω : AmbientForm (HSpace n) 2} (hω : ∀ r : ℕ, ContDiff ℝ r ω) (hωX : ClosedAlong X ω)
    {c : Chain 2 (Fin 4 → ℂ)} (hcX : ChainIn t4_T4 c) (hcS : IsSmoothChain c)
    (hcC : boundary 1 c = 0) :
    ∃ (q : Fin 4 → Fin 4 → ℚ) (B : Chain 3 (HSpace n)),
      ChainIn X B ∧ IsSmoothChain B ∧
      boundary 2 B = pushChain Φ c -
        (∑ a : Fin 4, ∑ b : Fin 4,
          if a < b then q a b • pushChain Φ (t4_torusCycle a b) else 0) ∧
      period ω (pushChain Φ c) =
        period ω (∑ a : Fin 4, ∑ b : Fin 4,
          if a < b then q a b • pushChain Φ (t4_torusCycle a b) else 0) := by
  obtain ⟨q, B, hBX, hBS, hBbd⟩ := t4_torus_h2_pushforward Φ hΦ_cd hΦ_X hcX hcS hcC
  exact ⟨q, B, hBX, hBS, hBbd, period_eq_of_homologous_of_closedAlong hω hωX hBX hBS hBbd⟩

end T4TorusH2


/-! ## High-degree forms are closed along smooth projective varieties; curves (Claude)

`closedAlong_of_highDegree`: on a smooth projective `X` of complex dimension `d`, every form of
degree `m ≥ 2d` is closed along `X` (its exterior derivative has degree `m + 1 > 2d`, and the
tangent vectors come from a chart of real dimension `2d`, so they are linearly dependent).
`closedAlong_curve`: every 2-form is closed along a smooth projective curve; hence
`period_boundary_eq_zero_curve` / `period_eq_of_homologous_curve`: periods of smooth 2-forms are
invariant under (continuous) homology on any smooth projective curve, not only `CP^1`. -/

section ClosedAlongHighDegree

lemma finrank_hChartSpace (d : ℕ) : Module.finrank ℝ (HChartSpace d) = d * 2 := by
  simp [HChartSpace, Module.finrank_pi_fintype, Complex.finrank_real_complex]

/-- Every form of degree `m ≥ 2d` is closed along a smooth projective variety of dimension `d`. -/
theorem closedAlong_of_highDegree {n d m : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X)
    (hm : 2 * d ≤ m) (ω : AmbientForm (HSpace n) m) : ClosedAlong X ω := by
  intro g hg hgX t ht
  obtain ⟨U, chartG, u₀, -, -, -, htan⟩ := tangent_in_chart_range hX hg ht hgX
  choose w hw using fun i : Fin (m + 1) => htan (Pi.single i (1 : ℝ))
  have hfun : (fun i : Fin (m + 1) => fderiv ℝ g t (Pi.single i (1 : ℝ))) =
      fun i => fderiv ℝ (fun r => projPt (chartG r)) u₀ (w i) := funext hw
  rw [hfun]
  have hdep : ¬ LinearIndependent ℝ w := by
    intro hli
    have h1 := hli.fintype_card_le_finrank
    rw [Fintype.card_fin, finrank_hChartSpace] at h1
    omega
  exact ((extDeriv ω (g t)).compContinuousLinearMap
    (fderiv ℝ (fun r => projPt (chartG r)) u₀)).toAlternatingMap.map_linearDependent w hdep

/-- Every 2-form is closed along a smooth projective curve. -/
theorem closedAlong_curve {n : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n 1 X)
    (ω : AmbientForm (HSpace n) 2) : ClosedAlong X ω :=
  closedAlong_of_highDegree hX le_rfl ω

/-- Top-degree period invariance with continuous bounding chains: on a smooth projective `X` of
dimension `d`, every smooth form of degree `m ≥ 2d` has zero period on the boundary of any
continuous chain in `X` whose boundary is smooth. -/
theorem period_boundary_eq_zero_highDegree {n d m : ℕ} {X : Set (HSpace n)}
    (hX : SmoothProj n d X) (hm : 2 * d ≤ m) {ω : AmbientForm (HSpace n) m}
    (hω : ∀ r : ℕ, ContDiff ℝ r ω) {b : Chain (m + 1) (HSpace n)} (hbX : ChainIn X b)
    (hbd : IsSmoothChain (boundary m b)) : period ω (boundary m b) = 0 :=
  period_boundary_eq_zero_continuous_of_closedAlong hX hω (closedAlong_of_highDegree hX hm ω) hbX hbd

/-- On a smooth projective curve, every smooth 2-form has zero period on the boundary of any
continuous 3-chain in the curve whose boundary is smooth. -/
theorem period_boundary_eq_zero_curve {n : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n 1 X)
    {ω : AmbientForm (HSpace n) 2} (hω : ∀ r : ℕ, ContDiff ℝ r ω) {b : Chain 3 (HSpace n)}
    (hbX : ChainIn X b) (hbd : IsSmoothChain (boundary 2 b)) : period ω (boundary 2 b) = 0 :=
  period_boundary_eq_zero_continuous_of_closedAlong hX hω (closedAlong_curve hX ω) hbX hbd

/-- Periods of smooth 2-forms are homology invariants on any smooth projective curve: smooth
2-chains differing by the boundary of a continuous 3-chain in the curve have equal periods. -/
theorem period_eq_of_homologous_curve {n : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n 1 X)
    {ω : AmbientForm (HSpace n) 2} (hω : ∀ r : ℕ, ContDiff ℝ r ω) {c₁ c₂ : Chain 2 (HSpace n)}
    (hc₁ : IsSmoothChain c₁) (hc₂ : IsSmoothChain c₂) {b : Chain 3 (HSpace n)} (hbX : ChainIn X b)
    (hdiff : boundary 2 b = c₁ - c₂) : period ω c₁ = period ω c₂ :=
  period_eq_of_homologous_continuous_of_closedAlong hX hω (closedAlong_curve hX ω) hc₁ hc₂ hbX hdiff

end ClosedAlongHighDegree


/-! ## Rational curves: transfer from `CP^1` (Claude)

If `X ⊆ HSpace n` is smoothly isomorphic to `CP1` by smooth ambient maps `φ`, `ψ` (mutually inverse
on `CP1` and `X`), then `H_2` of `X` (smooth chains) is generated by `φ_# p1_Sfund`
(`rational_deg2_homologous`), and a smooth 2-cycle `c` bounds in `X` iff the Fubini-Study period
of `ψ_# c` vanishes, i.e. iff `∫_c ψ^* ω_FS = 0` (`rational_deg2_bounds_iff`). Instance: the conic
(Veronese image of `CP^1` in `CP^2`), `conic_deg2_bounds_iff`. -/

section RationalCurves

variable {n : ℕ} {X : Set (HSpace n)} {φ : C(HSpace 1, HSpace n)} {ψ : C(HSpace n, HSpace 1)}

/-- Every smooth 2-cycle on a smooth rational curve is homologous to a multiple of `φ_# [CP^1]`. -/
theorem rational_deg2_homologous (hφ : ∀ r : ℕ, ContDiff ℝ r φ) (hψ : ∀ r : ℕ, ContDiff ℝ r ψ)
    (hφX : ∀ Q ∈ CP1, φ Q ∈ X) (hψX : ∀ P ∈ X, ψ P ∈ CP1) (hφψ : ∀ P ∈ X, φ (ψ P) = P)
    {c : Chain 2 (HSpace n)} (hcX : ChainIn X c) (hcS : IsSmoothChain c) (hcC : boundary 1 c = 0) :
    ∃ q : ℚ, ∃ B : Chain 3 (HSpace n), ChainIn X B ∧ IsSmoothChain B ∧
      boundary 2 B = c - q • pushChain φ p1_Sfund := by
  have h1X : ChainIn CP1 (pushChain ψ c) := chainIn_pushChain ψ (fun P hP => hψX P hP) hcX
  have h1S : IsSmoothChain (pushChain ψ c) := isSmoothChain_pushChain hψ hcS
  have h1C : boundary 1 (pushChain ψ c) = 0 := by rw [boundary_pushChain, hcC, map_zero]
  obtain ⟨q, B₁, hB₁X, hB₁S, hB₁⟩ := p1_deg2_homologous_Sfund h1X h1S h1C
  have hback : pushChain φ (pushChain ψ c) = c := by
    rw [← pushChain_comp, pn_pushChain_congr (g := ContinuousMap.id _) (fun P hP => hφψ P hP) hcX,
      pushChain_id]
  refine ⟨q, pushChain φ B₁, chainIn_pushChain φ (fun Q hQ => hφX Q hQ) hB₁X,
    isSmoothChain_pushChain hφ hB₁S, ?_⟩
  rw [boundary_pushChain, hB₁, map_sub, map_smul, hback]

/-- de Rham injectivity on a smooth rational curve: a smooth 2-cycle bounds a smooth 3-chain in `X`
iff its pulled-back Fubini-Study period `period ω_FS (ψ_# c)` vanishes. -/
theorem rational_deg2_bounds_iff (hφ : ∀ r : ℕ, ContDiff ℝ r φ) (hψ : ∀ r : ℕ, ContDiff ℝ r ψ)
    (hφX : ∀ Q ∈ CP1, φ Q ∈ X) (hψX : ∀ P ∈ X, ψ P ∈ CP1) (hφψ : ∀ P ∈ X, φ (ψ P) = P)
    {c : Chain 2 (HSpace n)} (hcX : ChainIn X c) (hcS : IsSmoothChain c) (hcC : boundary 1 c = 0) :
    (∃ b : Chain 3 (HSpace n), ChainIn X b ∧ IsSmoothChain b ∧ boundary 2 b = c) ↔
      period p1_omegaFS (pushChain ψ c) = 0 := by
  constructor
  · rintro ⟨b, hbX, hbS, rfl⟩
    rw [← boundary_pushChain]
    exact p1_period_boundary2_eq_zero p1_contDiff_omegaFS
      (chainIn_pushChain ψ (fun P hP => hψX P hP) hbX) (isSmoothChain_pushChain hψ hbS)
  · intro hper
    have h1X : ChainIn CP1 (pushChain ψ c) := chainIn_pushChain ψ (fun P hP => hψX P hP) hcX
    have h1S : IsSmoothChain (pushChain ψ c) := isSmoothChain_pushChain hψ hcS
    have h1C : boundary 1 (pushChain ψ c) = 0 := by rw [boundary_pushChain, hcC, map_zero]
    obtain ⟨b₁, hb₁X, hb₁S, hb₁⟩ := dri_deg2_P1 h1X h1S h1C hper
    have hback : pushChain φ (pushChain ψ c) = c := by
      rw [← pushChain_comp, pn_pushChain_congr (g := ContinuousMap.id _) (fun P hP => hφψ P hP) hcX,
        pushChain_id]
    exact ⟨pushChain φ b₁, chainIn_pushChain φ (fun Q hQ => hφX Q hQ) hb₁X,
      isSmoothChain_pushChain hφ hb₁S, by rw [boundary_pushChain, hb₁, hback]⟩

/-! ### The conic `{[a^2 : ab : b^2]}` in `CP^2` -/

/-- The Veronese map `ℂ^2 → ℂ^3`, `(a, b) ↦ (a^2, ab, b^2)`. -/
def ver (w : Fin 2 → ℂ) : Fin 3 → ℂ := ![w 0 * w 0, w 0 * w 1, w 1 * w 1]

/-- The conic: image of `CP^1` under the Veronese map. -/
def conic : Set (HSpace 2) := {P | ∃ w : Fin 2 → ℂ, w ≠ 0 ∧ projPt (ver w) = P}

/-- Index maps with `ver w i = w (vrA i) * w (vrB i)`. -/
def vrA : Fin 3 → Fin 2 := ![0, 0, 1]
def vrB : Fin 3 → Fin 2 := ![0, 1, 1]

lemma ver_eq (w : Fin 2 → ℂ) (i : Fin 3) : ver w i = w (vrA i) * w (vrB i) := by
  fin_cases i <;> rfl

lemma ver_zero (w : Fin 2 → ℂ) : ver w 0 = w 0 * w 0 := rfl
lemma ver_one (w : Fin 2 → ℂ) : ver w 1 = w 0 * w 1 := rfl
lemma ver_two (w : Fin 2 → ℂ) : ver w 2 = w 1 * w 1 := rfl

/-- Numerator of the Veronese action on `HSpace 1`. -/
def vrQuad (Q : HSpace 1) : HSpace 2 := fun ij => Q (vrA ij.1, vrA ij.2) * Q (vrB ij.1, vrB ij.2)

/-- `φ`: the Veronese action, normalised by its (clamped) trace. -/
noncomputable def vrPhi (Q : HSpace 1) : HSpace 2 :=
  fun ij => (((p1b_posClamp (1 / 2) (pnTr (vrQuad Q)).re)⁻¹ : ℝ) : ℂ) * vrQuad Q ij

/-- Numerator of the inverse map: the sum of the two diagonal 2-by-2 blocks. -/
def vrR (P : HSpace 2) : HSpace 1 :=
  fun ab => P (ab.1.castSucc, ab.2.castSucc) + P (ab.1.succ, ab.2.succ)

/-- `ψ`: the block sum, normalised by its (clamped) trace. -/
noncomputable def vrPsi (P : HSpace 2) : HSpace 1 :=
  fun ab => (((p1b_posClamp (1 / 2) (pnTr (vrR P)).re)⁻¹ : ℝ) : ℂ) * vrR P ab

lemma vr_normSum2 (w : Fin 2 → ℂ) :
    ∑ j, w j * star (w j) = ((Complex.normSq (w 0) + Complex.normSq (w 1) : ℝ) : ℂ) := by
  rw [pn_normSum, Fin.sum_univ_two]

lemma vr_normSum3 (w : Fin 2 → ℂ) :
    ∑ j, ver w j * star (ver w j) = ((Complex.normSq (w 0) ^ 2 +
      Complex.normSq (w 0) * Complex.normSq (w 1) + Complex.normSq (w 1) ^ 2 : ℝ) : ℂ) := by
  rw [pn_normSum, Fin.sum_univ_three, ver_zero, ver_one, ver_two, Complex.normSq_mul,
    Complex.normSq_mul, Complex.normSq_mul]
  ring_nf

lemma vrQuad_projPt (w : Fin 2 → ℂ) :
    vrQuad (projPt w) = fun ij => ver w ij.1 * star (ver w ij.2) / (∑ j, w j * star (w j)) ^ 2 := by
  funext ij
  simp only [vrQuad, projPt, ver_eq, star_mul']
  ring

lemma vr_tr_quad (w : Fin 2 → ℂ) :
    pnTr (vrQuad (projPt w)) = (((Complex.normSq (w 0) ^ 2 + Complex.normSq (w 0) * Complex.normSq (w 1)
      + Complex.normSq (w 1) ^ 2) / (Complex.normSq (w 0) + Complex.normSq (w 1)) ^ 2 : ℝ) : ℂ) := by
  rw [vrQuad_projPt]
  simp only [pnTr]
  rw [← Finset.sum_div, vr_normSum3, vr_normSum2]
  push_cast
  rfl

lemma vrPhi_projPt {w : Fin 2 → ℂ} (hw : w ≠ 0) : vrPhi (projPt w) = projPt (ver w) := by
  set x := Complex.normSq (w 0) with hxd
  set y := Complex.normSq (w 1) with hyd
  have hx : 0 ≤ x := Complex.normSq_nonneg _
  have hy : 0 ≤ y := Complex.normSq_nonneg _
  have hpos : 0 < x + y := by
    have := pn_normSq_sum_pos hw
    rwa [Fin.sum_univ_two] at this
  have hle : (1 / 2 : ℝ) ≤ (x ^ 2 + x * y + y ^ 2) / (x + y) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg x, sq_nonneg y]
  have hv : 0 < x ^ 2 + x * y + y ^ 2 := by nlinarith [mul_nonneg hx hy, mul_pos hpos hpos]
  funext ij
  simp only [vrPhi]
  rw [vr_tr_quad, Complex.ofReal_re, p1b_posClamp_eq_self (by norm_num) hle, vrQuad_projPt]
  simp only [projPt]
  rw [vr_normSum3, vr_normSum2, Complex.ofReal_inv, Complex.ofReal_div]
  have h1 : ((x + y : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hpos.ne'
  have h2 : ((x ^ 2 + x * y + y ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hv.ne'
  simp only [← hxd, ← hyd]
  have h1' : (x : ℂ) + y ≠ 0 := by exact_mod_cast h1
  have h2' : (x : ℂ) ^ 2 + x * y + y ^ 2 ≠ 0 := by exact_mod_cast h2
  have h3' : (x : ℂ) * y + x ^ 2 + y ^ 2 ≠ 0 := by
    have : (x : ℂ) * y + x ^ 2 + y ^ 2 = x ^ 2 + x * y + y ^ 2 := by ring
    rw [this]; exact h2'
  have h4' : (x : ℂ) * y * 2 + x ^ 2 + y ^ 2 ≠ 0 := by
    have : (x : ℂ) * y * 2 + x ^ 2 + y ^ 2 = (x + y) ^ 2 := by ring
    rw [this]; exact pow_ne_zero 2 h1'
  push_cast
  field_simp

lemma vrR_projPt_ver (w : Fin 2 → ℂ) :
    vrR (projPt (ver w)) = fun ab => (∑ j, w j * star (w j)) * (w ab.1 * star (w ab.2)) /
      (∑ j, ver w j * star (ver w j)) := by
  funext ab
  obtain ⟨a, b⟩ := ab
  simp only [vrR, projPt]
  rw [← add_div]
  congr 1
  rw [Fin.sum_univ_two]
  fin_cases a <;> fin_cases b <;>
    simp [ver, star_mul'] <;> ring

lemma vr_tr_R (w : Fin 2 → ℂ) :
    pnTr (vrR (projPt (ver w))) = (((Complex.normSq (w 0) + Complex.normSq (w 1)) ^ 2 /
      (Complex.normSq (w 0) ^ 2 + Complex.normSq (w 0) * Complex.normSq (w 1) +
        Complex.normSq (w 1) ^ 2) : ℝ) : ℂ) := by
  rw [vrR_projPt_ver]
  simp only [pnTr]
  rw [← Finset.sum_div, ← Finset.mul_sum, vr_normSum3, vr_normSum2]
  push_cast
  ring

lemma vrPsi_projPt_ver {w : Fin 2 → ℂ} (hw : w ≠ 0) : vrPsi (projPt (ver w)) = projPt w := by
  set x := Complex.normSq (w 0) with hxd
  set y := Complex.normSq (w 1) with hyd
  have hx : 0 ≤ x := Complex.normSq_nonneg _
  have hy : 0 ≤ y := Complex.normSq_nonneg _
  have hpos : 0 < x + y := by
    have := pn_normSq_sum_pos hw
    rwa [Fin.sum_univ_two] at this
  have hv : 0 < x ^ 2 + x * y + y ^ 2 := by nlinarith [mul_nonneg hx hy, mul_pos hpos hpos]
  have hle : (1 / 2 : ℝ) ≤ (x + y) ^ 2 / (x ^ 2 + x * y + y ^ 2) := by
    rw [le_div_iff₀ hv]
    nlinarith [mul_nonneg hx hy]
  funext ab
  simp only [vrPsi]
  rw [vr_tr_R, Complex.ofReal_re, p1b_posClamp_eq_self (by norm_num) hle, vrR_projPt_ver]
  simp only [projPt]
  rw [vr_normSum3, vr_normSum2, Complex.ofReal_inv, Complex.ofReal_div]
  have h1 : ((x + y : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hpos.ne'
  have h2 : ((x ^ 2 + x * y + y ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hv.ne'
  simp only [← hxd, ← hyd]
  have h1' : (x : ℂ) + y ≠ 0 := by exact_mod_cast h1
  have h2' : (x : ℂ) ^ 2 + x * y + y ^ 2 ≠ 0 := by exact_mod_cast h2
  have h3' : (x : ℂ) * y + x ^ 2 + y ^ 2 ≠ 0 := by
    have : (x : ℂ) * y + x ^ 2 + y ^ 2 = x ^ 2 + x * y + y ^ 2 := by ring
    rw [this]; exact h2'
  have h4' : (x : ℂ) * y * 2 + x ^ 2 + y ^ 2 ≠ 0 := by
    have : (x : ℂ) * y * 2 + x ^ 2 + y ^ 2 = (x + y) ^ 2 := by ring
    rw [this]; exact pow_ne_zero 2 h1'
  push_cast
  field_simp
  have key : ((x : ℂ) * y + x ^ 2 + y ^ 2) * ((x : ℂ) * y + x ^ 2 + y ^ 2)⁻¹ = 1 := mul_inv_cancel₀ h3'
  linear_combination (w ab.1 * star (w ab.2)) * key

lemma vr_contDiff_phi (k : ℕ) : ContDiff ℝ k vrPhi := by
  have hq : ∀ ij : Fin 3 × Fin 3, ContDiff ℝ k (fun Q : HSpace 1 => vrQuad Q ij) := fun ij =>
    (contDiff_apply ℝ ℂ _).mul (contDiff_apply ℝ ℂ _)
  have htr : ContDiff ℝ k (fun Q : HSpace 1 => (pnTr (vrQuad Q)).re) := by
    show ContDiff ℝ k (fun Q : HSpace 1 => (∑ i, vrQuad Q (i, i)).re)
    exact Complex.reCLM.contDiff.comp (ContDiff.sum (s := Finset.univ) fun i _ => hq (i, i))
  have hcl : ContDiff ℝ k (fun Q : HSpace 1 => (p1b_posClamp (1 / 2) (pnTr (vrQuad Q)).re)⁻¹) :=
    ((p1b_contDiff_posClamp (1 / 2) k).comp htr).inv fun Q =>
      (lt_of_lt_of_le (by norm_num) (p1b_half_le_posClamp (by norm_num : (0 : ℝ) < 1 / 2))).ne'
  exact contDiff_pi.2 fun ij => (Complex.ofRealCLM.contDiff.comp hcl).mul (hq ij)

lemma vr_contDiff_psi (k : ℕ) : ContDiff ℝ k vrPsi := by
  have hr : ∀ ab : Fin 2 × Fin 2, ContDiff ℝ k (fun P : HSpace 2 => vrR P ab) := fun ab =>
    (contDiff_apply ℝ ℂ _).add (contDiff_apply ℝ ℂ _)
  have htr : ContDiff ℝ k (fun P : HSpace 2 => (pnTr (vrR P)).re) := by
    show ContDiff ℝ k (fun P : HSpace 2 => (∑ i, vrR P (i, i)).re)
    exact Complex.reCLM.contDiff.comp (ContDiff.sum (s := Finset.univ) fun i _ => hr (i, i))
  have hcl : ContDiff ℝ k (fun P : HSpace 2 => (p1b_posClamp (1 / 2) (pnTr (vrR P)).re)⁻¹) :=
    ((p1b_contDiff_posClamp (1 / 2) k).comp htr).inv fun P =>
      (lt_of_lt_of_le (by norm_num) (p1b_half_le_posClamp (by norm_num : (0 : ℝ) < 1 / 2))).ne'
  exact contDiff_pi.2 fun ab => (Complex.ofRealCLM.contDiff.comp hcl).mul (hr ab)

/-- `φ : CP^1 → conic` as a continuous map. -/
noncomputable def vrPhiC : C(HSpace 1, HSpace 2) := ⟨vrPhi, (vr_contDiff_phi 0).continuous⟩

/-- `ψ : conic → CP^1` as a continuous map. -/
noncomputable def vrPsiC : C(HSpace 2, HSpace 1) := ⟨vrPsi, (vr_contDiff_psi 0).continuous⟩

lemma vr_phi_mem {Q : HSpace 1} (hQ : Q ∈ CP1) : vrPhiC Q ∈ conic := by
  obtain ⟨w, hw, rfl⟩ := hQ
  exact ⟨w, hw, (vrPhi_projPt hw).symm⟩

lemma vr_psi_mem {P : HSpace 2} (hP : P ∈ conic) : vrPsiC P ∈ CP1 := by
  obtain ⟨w, hw, rfl⟩ := hP
  exact ⟨w, hw, (vrPsi_projPt_ver hw).symm⟩

lemma vr_phi_psi {P : HSpace 2} (hP : P ∈ conic) : vrPhiC (vrPsiC P) = P := by
  obtain ⟨w, hw, rfl⟩ := hP
  show vrPhi (vrPsi (projPt (ver w))) = projPt (ver w)
  rw [vrPsi_projPt_ver hw, vrPhi_projPt hw]

lemma vr_psi_phi {Q : HSpace 1} (hQ : Q ∈ CP1) : vrPsiC (vrPhiC Q) = Q := by
  obtain ⟨w, hw, rfl⟩ := hQ
  show vrPsi (vrPhi (projPt w)) = projPt w
  rw [vrPhi_projPt hw, vrPsi_projPt_ver hw]

/-- `H_2` of the conic: every smooth 2-cycle on the conic is smoothly homologous in the conic to a
rational multiple of the image of the fundamental cycle of `CP^1`. -/
theorem conic_deg2_homologous {c : Chain 2 (HSpace 2)} (hcX : ChainIn conic c)
    (hcS : IsSmoothChain c) (hcC : boundary 1 c = 0) :
    ∃ q : ℚ, ∃ B : Chain 3 (HSpace 2), ChainIn conic B ∧ IsSmoothChain B ∧
      boundary 2 B = c - q • pushChain vrPhiC p1_Sfund :=
  rational_deg2_homologous vr_contDiff_phi vr_contDiff_psi (fun _ hQ => vr_phi_mem hQ)
    (fun _ hP => vr_psi_mem hP) (fun _ hP => vr_phi_psi hP) hcX hcS hcC

/-- de Rham injectivity on the conic: a smooth 2-cycle bounds a smooth 3-chain in the conic iff its
pulled-back Fubini-Study period vanishes. -/
theorem conic_deg2_bounds_iff {c : Chain 2 (HSpace 2)} (hcX : ChainIn conic c)
    (hcS : IsSmoothChain c) (hcC : boundary 1 c = 0) :
    (∃ b : Chain 3 (HSpace 2), ChainIn conic b ∧ IsSmoothChain b ∧ boundary 2 b = c) ↔
      period p1_omegaFS (pushChain vrPsiC c) = 0 :=
  rational_deg2_bounds_iff vr_contDiff_phi vr_contDiff_psi (fun _ hQ => vr_phi_mem hQ)
    (fun _ hP => vr_psi_mem hP) (fun _ hP => vr_phi_psi hP) hcX hcS hcC

end RationalCurves


/-! ## Smoothness of pulled-back 2-forms (Claude)

`pullbackForm f ω x = (ω (f x)) ∘ (Df x, Df x)`. `contDiff_pullbackForm`: smooth `f` and smooth `ω`
give a smooth pulled-back 2-form. Mathlib has no smoothness lemma for alternating-map operations, so
we curry (`alt2Curry`, through Mathlib's currying isometries), compose curried linear maps
(`ContDiff.clm_comp`), and come back by antisymmetrisation (`alt2Antisym`).
`period_pullbackForm`: change of variables, `period (f^* ω) c = period ω (f_# c)` for smooth `c`. -/

section PullbackForms

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Antisymmetrisation `B ↦ (v ↦ (B v₀ v₁ - B v₁ v₀) / 2)` of a bilinear form, as an alternating map. -/
noncomputable def alt2AntisymFun (B : E →L[ℝ] E →L[ℝ] ℂ) : E [⋀^Fin 2]→ₗ[ℝ] ℂ :=
  AlternatingMap.mk
    { toFun := fun v => (B (v 0) (v 1) - B (v 1) (v 0)) / 2
      map_update_add' := fun v l x y => by
        fin_cases l
        · simp only [Fin.zero_eta, Function.update_self,
            Function.update_of_ne (show (1 : Fin 2) ≠ 0 by simp), map_add,
            add_apply]
          ring
        · simp only [Fin.mk_one, Function.update_self,
            Function.update_of_ne (show (0 : Fin 2) ≠ 1 by simp), map_add,
            add_apply]
          ring
      map_update_smul' := fun v l r x => by
        fin_cases l
        · simp only [Fin.zero_eta, Function.update_self,
            Function.update_of_ne (show (1 : Fin 2) ≠ 0 by simp), map_smul,
            smul_apply, Complex.real_smul]
          ring
        · simp only [Fin.mk_one, Function.update_self,
            Function.update_of_ne (show (0 : Fin 2) ≠ 1 by simp), map_smul,
            smul_apply, Complex.real_smul]
          ring }
    (fun v i j hij hne => by
      have hv01 : v 0 = v 1 := by
        fin_cases i <;> fin_cases j
        · exact absurd rfl hne
        · exact hij
        · exact hij.symm
        · exact absurd rfl hne
      change (B (v 0) (v 1) - B (v 1) (v 0)) / 2 = 0
      rw [hv01, sub_self, zero_div])

lemma alt2AntisymFun_apply (B : E →L[ℝ] E →L[ℝ] ℂ) (v : Fin 2 → E) :
    alt2AntisymFun B v = (B (v 0) (v 1) - B (v 1) (v 0)) / 2 := rfl

lemma alt2AntisymFun_bound (B : E →L[ℝ] E →L[ℝ] ℂ) (v : Fin 2 → E) :
    ‖alt2AntisymFun B v‖ ≤ ‖B‖ * ∏ i, ‖v i‖ := by
  rw [alt2AntisymFun_apply, Fin.prod_univ_two, norm_div]
  have h1 : ‖B (v 0) (v 1)‖ ≤ ‖B‖ * (‖v 0‖ * ‖v 1‖) := by
    calc ‖B (v 0) (v 1)‖ ≤ ‖B (v 0)‖ * ‖v 1‖ := (B (v 0)).le_opNorm _
      _ ≤ ‖B‖ * ‖v 0‖ * ‖v 1‖ := by gcongr; exact B.le_opNorm _
      _ = ‖B‖ * (‖v 0‖ * ‖v 1‖) := by ring
  have h2 : ‖B (v 1) (v 0)‖ ≤ ‖B‖ * (‖v 0‖ * ‖v 1‖) := by
    calc ‖B (v 1) (v 0)‖ ≤ ‖B (v 1)‖ * ‖v 0‖ := (B (v 1)).le_opNorm _
      _ ≤ ‖B‖ * ‖v 1‖ * ‖v 0‖ := by gcongr; exact B.le_opNorm _
      _ = ‖B‖ * (‖v 0‖ * ‖v 1‖) := by ring
  have h2' : ‖(2 : ℂ)‖ = 2 := by simp
  rw [h2']
  calc ‖B (v 0) (v 1) - B (v 1) (v 0)‖ / 2 ≤ (‖B (v 0) (v 1)‖ + ‖B (v 1) (v 0)‖) / 2 := by
        gcongr; exact norm_sub_le _ _
    _ ≤ ‖B‖ * (‖v 0‖ * ‖v 1‖) := by linarith

/-- Antisymmetrisation as a continuous linear map. -/
noncomputable def alt2Antisym : (E →L[ℝ] E →L[ℝ] ℂ) →L[ℝ] (E [⋀^Fin 2]→L[ℝ] ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun B => (alt2AntisymFun B).mkContinuous ‖B‖ (alt2AntisymFun_bound B)
      map_add' := fun B₁ B₂ => by
        ext v
        simp only [AlternatingMap.coe_mkContinuous, alt2AntisymFun_apply,
          ContinuousAlternatingMap.add_apply, add_apply]
        ring
      map_smul' := fun r B => by
        ext v
        simp only [AlternatingMap.coe_mkContinuous, alt2AntisymFun_apply,
          ContinuousAlternatingMap.smul_apply, smul_apply, RingHom.id_apply,
          Complex.real_smul]
        ring }
    1 (fun B => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      exact (alt2AntisymFun B).mkContinuous_norm_le (norm_nonneg B) (alt2AntisymFun_bound B))

lemma alt2Antisym_apply (B : E →L[ℝ] E →L[ℝ] ℂ) (v : Fin 2 → E) :
    alt2Antisym B v = (B (v 0) (v 1) - B (v 1) (v 0)) / 2 := rfl

/-- Currying of 2-forms, `A ↦ (v ↦ w ↦ A ![v, w])`, as a continuous linear map (through Mathlib's
currying isometries). -/
noncomputable def alt2Curry : (E [⋀^Fin 2]→L[ℝ] ℂ) →L[ℝ] (E →L[ℝ] E →L[ℝ] ℂ) :=
  (ContinuousLinearMap.compL ℝ E (ContinuousMultilinearMap ℝ (fun _ : Fin 1 => E) ℂ) (E →L[ℝ] ℂ)
      (continuousMultilinearCurryFin1 ℝ E ℂ).toContinuousLinearEquiv.toContinuousLinearMap).comp
    ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => E) ℂ).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (ContinuousAlternatingMap.toContinuousMultilinearMapLI (𝕜 := ℝ) (E := E) (F := ℂ)
        (ι := Fin 2)).toContinuousLinearMap)

lemma alt2Curry_apply (A : E [⋀^Fin 2]→L[ℝ] ℂ) (v w : E) : alt2Curry A v w = A ![v, w] := by
  simp only [alt2Curry, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
    continuousMultilinearCurryLeftEquiv_apply, continuousMultilinearCurryFin1_apply,
    LinearIsometry.coe_toContinuousLinearMap,
    ContinuousAlternatingMap.toContinuousMultilinearMapLI_apply]
  have e : (Fin.cons v (Fin.snoc 0 w) : Fin 2 → E) = ![v, w] := by
    funext i
    fin_cases i
    · rfl
    · simp
  rw [e]
  rfl

lemma alt2Curry_norm_le (A : E [⋀^Fin 2]→L[ℝ] ℂ) : ‖alt2Curry A‖ ≤ ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  rw [alt2Curry_apply]
  calc ‖A ![v, w]‖ ≤ ‖A‖ * ∏ i, ‖(![v, w] : Fin 2 → E) i‖ := A.le_opNorm _
    _ = ‖A‖ * ‖v‖ * ‖w‖ := by
      rw [Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      ring

lemma alt2Curry_isBounded :
    IsBoundedLinearMap ℝ (fun A : E [⋀^Fin 2]→L[ℝ] ℂ => alt2Curry A) :=
  ⟨⟨fun A B => map_add alt2Curry A B, fun c A => map_smul alt2Curry c A⟩,
    ⟨1, one_pos, fun A => by rw [one_mul]; exact alt2Curry_norm_le A⟩⟩

lemma alt2Antisym_isBounded :
    IsBoundedLinearMap ℝ (fun B : E →L[ℝ] E →L[ℝ] ℂ => (alt2Antisym B : E [⋀^Fin 2]→L[ℝ] ℂ)) :=
  ⟨⟨fun A B => map_add alt2Antisym A B, fun c A => map_smul alt2Antisym c A⟩,
    ⟨1, one_pos, fun B => by
      rw [one_mul]
      exact (alt2AntisymFun B).mkContinuous_norm_le (norm_nonneg B) (alt2AntisymFun_bound B)⟩⟩

omit [NormedSpace ℝ E] in
lemma precomp_isBounded {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] :
    IsBoundedLinearMap ℝ (fun L : E' →L[ℝ] F => (ContinuousLinearMap.compL ℝ E' F ℂ).flip L) :=
  ⟨⟨fun A B => map_add _ A B, fun c A => map_smul _ c A⟩,
    ⟨1, one_pos, fun L => by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun φ => ?_
      rw [ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply, mul_comm]
      exact ContinuousLinearMap.opNorm_comp_le _ _⟩⟩

/-- The pull-back of a 2-form along a map: `x ↦ ω (f x) (Df x ·, Df x ·)`. -/
noncomputable def pullbackForm (f : E → F) (ω : F → F [⋀^Fin 2]→L[ℝ] ℂ) :
    E → E [⋀^Fin 2]→L[ℝ] ℂ :=
  fun x => (ω (f x)).compContinuousLinearMap (fderiv ℝ f x)

lemma pullbackForm_apply (f : E → F) (ω : F → F [⋀^Fin 2]→L[ℝ] ℂ) (x : E) (v : Fin 2 → E) :
    pullbackForm f ω x v = ω (f x) (fun i => fderiv ℝ f x (v i)) := rfl

lemma pullbackForm_eq_antisym (f : E → F) (ω : F → F [⋀^Fin 2]→L[ℝ] ℂ) (x : E) :
    pullbackForm f ω x = alt2Antisym (((ContinuousLinearMap.compL ℝ E F ℂ).flip (fderiv ℝ f x)).comp
      ((alt2Curry (ω (f x))).comp (fderiv ℝ f x))) := by
  ext v
  rw [alt2Antisym_apply, pullbackForm_apply]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply, alt2Curry_apply]
  have hv : (fun i => fderiv ℝ f x (v i)) = ![fderiv ℝ f x (v 0), fderiv ℝ f x (v 1)] := by
    funext i; fin_cases i <;> rfl
  have hswap : (ω (f x)) ![fderiv ℝ f x (v 1), fderiv ℝ f x (v 0)] =
      -(ω (f x)) ![fderiv ℝ f x (v 0), fderiv ℝ f x (v 1)] := by
    have h : (ω (f x)) (![fderiv ℝ f x (v 0), fderiv ℝ f x (v 1)] ∘ Equiv.swap 0 1) =
        -(ω (f x)) ![fderiv ℝ f x (v 0), fderiv ℝ f x (v 1)] :=
      (ω (f x)).toAlternatingMap.map_swap _ (show (0 : Fin 2) ≠ 1 by simp)
    have e : (![fderiv ℝ f x (v 0), fderiv ℝ f x (v 1)] ∘ Equiv.swap 0 1 : Fin 2 → F) =
        ![fderiv ℝ f x (v 1), fderiv ℝ f x (v 0)] := by
      funext i; fin_cases i <;> rfl
    rw [e] at h
    exact h
  rw [hv, hswap]
  ring

/-- Smooth maps pull smooth 2-forms back to smooth 2-forms. -/
theorem contDiff_pullbackForm {f : E → F} {ω : F → F [⋀^Fin 2]→L[ℝ] ℂ}
    (hf : ∀ r : ℕ, ContDiff ℝ r f) (hω : ∀ r : ℕ, ContDiff ℝ r ω) (r : ℕ) :
    ContDiff ℝ r (pullbackForm f ω) := by
  have hL : ContDiff ℝ r (fderiv ℝ f) := (hf (r + 1)).fderiv_right (by push_cast; exact le_rfl)
  have hT : ContDiff ℝ r (fun x => alt2Curry (ω (f x))) :=
    (alt2Curry_isBounded (E := F)).contDiff.comp ((hω r).comp (hf r))
  have hK : ContDiff ℝ r (fun x => (ContinuousLinearMap.compL ℝ E F ℂ).flip (fderiv ℝ f x)) :=
    (precomp_isBounded (F := F) (E' := E)).contDiff.comp hL
  have h := (alt2Antisym_isBounded (E := E)).contDiff.comp (hK.clm_comp (hT.clm_comp hL))
  convert h using 1
  funext x
  exact pullbackForm_eq_antisym f ω x

end PullbackForms

/-! ### Change of variables for periods -/

/-- `simplexPeriod (f^* ω) s = simplexPeriod ω (f ∘ s)` for smooth `f` and a smooth simplex `s`. -/
lemma simplexPeriod_pullbackForm {n m : ℕ} {ω : AmbientForm (HSpace n) 2} {f : C(HSpace m, HSpace n)}
    (hf : ∀ r : ℕ, ContDiff ℝ r f) {s : Simplex 2 (HSpace m)} (hs : IsSmoothSimplex s) :
    simplexPeriod (pullbackForm f ω) s = simplexPeriod ω (pushSimplex f s) := by
  let g := simplexExtension s
  have hg_eq : g = Classical.choose hs := by simp [g, simplexExtension, hs]
  have hspec := Classical.choose_spec hs
  have hg_cd : ∀ r : ℕ, ContDiff ℝ r g := by rw [hg_eq]; exact hspec.1
  have hgs : ∀ t : BarySimplex 2, g (fun i => t.val i.succ) = s t := by rw [hg_eq]; exact hspec.2
  rw [simplexPeriod_eq_of_extension ω (g := fun u => f (g u))
    (fun r => (hf r).comp (hg_cd r))
    (fun t => by simp only [pushSimplex, ContinuousMap.comp_apply]; rw [hgs])]
  show ∫ t in S_wp_hodge_conjecture.stdSimplex 2,
    pullbackForm f ω (g t) (fun i => fderiv ℝ g t (Pi.single i (1 : ℝ))) = _
  refine setIntegral_congr_fun (measurableSet_stdSimplex 2) fun t _ => ?_
  have hfd : fderiv ℝ (fun u => f (g u)) t = (fderiv ℝ f (g t)).comp (fderiv ℝ g t) :=
    fderiv_comp t (((hf 1).differentiable one_ne_zero) (g t))
      (((hg_cd 1).differentiable one_ne_zero) t)
  simp only [hfd, ContinuousLinearMap.comp_apply, pullbackForm_apply]

/-- Change of variables: `period (f^* ω) c = period ω (f_# c)` for every smooth 2-chain `c`. -/
theorem period_pullbackForm {n m : ℕ} {ω : AmbientForm (HSpace n) 2} {f : C(HSpace m, HSpace n)}
    (hf : ∀ r : ℕ, ContDiff ℝ r f) {c : Chain 2 (HSpace m)} (hc : IsSmoothChain c) :
    period (pullbackForm f ω) c = period ω (pushChain f c) := by
  have hsum : c = ∑ s ∈ c.support, (c s) • Finsupp.single s (1 : ℚ) := by
    conv_lhs => rw [← Finsupp.sum_single c]
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp [Finsupp.smul_single]
  rw [hsum, map_sum, pn_period_sum, pn_period_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [map_smul, period_smul, period_smul, pushChain_single, pn_period_single, pn_period_single,
    simplexPeriod_pullbackForm hf (hc s (Finsupp.mem_support_iff.1 hs))]

/-! ### Rational curves with an ambient detecting form -/

/-- On a smooth rational curve, a smooth 2-cycle bounds iff its period against the smooth ambient
2-form `ψ^* ω_FS` vanishes. -/
theorem rational_deg2_bounds_iff_form {n : ℕ} {X : Set (HSpace n)} {φ : C(HSpace 1, HSpace n)}
    {ψ : C(HSpace n, HSpace 1)} (hφ : ∀ r : ℕ, ContDiff ℝ r φ) (hψ : ∀ r : ℕ, ContDiff ℝ r ψ)
    (hφX : ∀ Q ∈ CP1, φ Q ∈ X) (hψX : ∀ P ∈ X, ψ P ∈ CP1) (hφψ : ∀ P ∈ X, φ (ψ P) = P)
    {c : Chain 2 (HSpace n)} (hcX : ChainIn X c) (hcS : IsSmoothChain c) (hcC : boundary 1 c = 0) :
    (∀ r : ℕ, ContDiff ℝ r (pullbackForm ψ p1_omegaFS)) ∧
    ((∃ b : Chain 3 (HSpace n), ChainIn X b ∧ IsSmoothChain b ∧ boundary 2 b = c) ↔
      period (pullbackForm ψ p1_omegaFS) c = 0) := by
  refine ⟨contDiff_pullbackForm hψ p1_contDiff_omegaFS, ?_⟩
  rw [period_pullbackForm hψ hcS]
  exact rational_deg2_bounds_iff hφ hψ hφX hψX hφψ hcX hcS hcC

/-- The conic, with the ambient detecting form `vrPsi^* ω_FS`. -/
theorem conic_deg2_bounds_iff_form {c : Chain 2 (HSpace 2)} (hcX : ChainIn conic c)
    (hcS : IsSmoothChain c) (hcC : boundary 1 c = 0) :
    (∀ r : ℕ, ContDiff ℝ r (pullbackForm vrPsiC p1_omegaFS)) ∧
    ((∃ b : Chain 3 (HSpace 2), ChainIn conic b ∧ IsSmoothChain b ∧ boundary 2 b = c) ↔
      period (pullbackForm vrPsiC p1_omegaFS) c = 0) :=
  rational_deg2_bounds_iff_form vr_contDiff_phi vr_contDiff_psi (fun _ hQ => vr_phi_mem hQ)
    (fun _ hP => vr_psi_mem hP) (fun _ hP => vr_phi_psi hP) hcX hcS hcC


/-! ## Transfer of `H_2(T^4)` to varieties smoothly isomorphic to the 4-torus (Claude)

Builds on Agy's `t4_torus_h2_span`. If `X ⊆ HSpace n` is smoothly isomorphic to the real 4-torus
`t4_T4` by smooth ambient maps `φ`, `ψ` (`φ` maps `T^4` into `X`, `ψ` maps `X` into `T^4`,
`φ ∘ ψ = id` on `X`), then every smooth 2-cycle on `X` is smoothly homologous in `X` to a rational
combination of the six images `φ_# T_ab` (`torus_deg2_homologous_of_iso`), so its period against any
smooth form closed along `X` is determined by the six torus periods (`torus_period_eq_of_iso`); in
particular for every `OffDiagonalTest` form on a smooth projective `X`
(`torus_offDiagonal_period_eq_of_iso`). This is the arbitrary-cycle step for `E1 × E2`, conditional
on such a smooth isomorphism (for an abelian surface: the real-analytic uniformisation). -/

section TorusTransfer

variable {n : ℕ} {X : Set (HSpace n)} {φ : C(Fin 4 → ℂ, HSpace n)} {ψ : C(HSpace n, Fin 4 → ℂ)}

/-- The rational combination `∑_{a<b} q a b • φ_# T_ab`. -/
noncomputable def torusComb (φ : C(Fin 4 → ℂ, HSpace n)) (q : Fin 4 → Fin 4 → ℚ) : Chain 2 (HSpace n) :=
  ∑ a : Fin 4, ∑ b : Fin 4, if a < b then q a b • pushChain φ (t4_torusCycle a b) else 0

/-- Every smooth 2-cycle on `X ≅ T^4` is homologous to a combination of the six torus images. -/
theorem torus_deg2_homologous_of_iso (hφ : ∀ r : ℕ, ContDiff ℝ r φ) (hψ : ∀ r : ℕ, ContDiff ℝ r ψ)
    (hφX : Set.MapsTo φ t4_T4 X) (hψX : ∀ P ∈ X, ψ P ∈ t4_T4) (hφψ : ∀ P ∈ X, φ (ψ P) = P)
    {c : Chain 2 (HSpace n)} (hcX : ChainIn X c) (hcS : IsSmoothChain c) (hcC : boundary 1 c = 0) :
    ∃ (q : Fin 4 → Fin 4 → ℚ) (B : Chain 3 (HSpace n)), ChainIn X B ∧ IsSmoothChain B ∧
      boundary 2 B = c - torusComb φ q := by
  have h1X : ChainIn t4_T4 (pushChain ψ c) := chainIn_pushChain ψ (fun P hP => hψX P hP) hcX
  have h1S : IsSmoothChain (pushChain ψ c) := isSmoothChain_pushChain hψ hcS
  have h1C : boundary 1 (pushChain ψ c) = 0 := by rw [boundary_pushChain, hcC, map_zero]
  obtain ⟨q, B, hBX, hBS, hB⟩ := t4_torus_h2_pushforward φ hφ hφX h1X h1S h1C
  have hback : pushChain φ (pushChain ψ c) = c := by
    rw [← pushChain_comp, pn_pushChain_congr (g := ContinuousMap.id _) (fun P hP => hφψ P hP) hcX,
      pushChain_id]
  exact ⟨q, B, hBX, hBS, by rw [hB, hback]; rfl⟩

/-- Periods of forms closed along `X ≅ T^4` are determined by the six torus periods. -/
theorem torus_period_eq_of_iso (hφ : ∀ r : ℕ, ContDiff ℝ r φ) (hψ : ∀ r : ℕ, ContDiff ℝ r ψ)
    (hφX : Set.MapsTo φ t4_T4 X) (hψX : ∀ P ∈ X, ψ P ∈ t4_T4) (hφψ : ∀ P ∈ X, φ (ψ P) = P)
    {ω : AmbientForm (HSpace n) 2} (hω : ∀ r : ℕ, ContDiff ℝ r ω) (hωX : ClosedAlong X ω)
    {c : Chain 2 (HSpace n)} (hcX : ChainIn X c) (hcS : IsSmoothChain c) (hcC : boundary 1 c = 0) :
    ∃ q : Fin 4 → Fin 4 → ℚ, period ω c =
      ∑ a : Fin 4, ∑ b : Fin 4, if a < b then (q a b : ℂ) * period ω (pushChain φ (t4_torusCycle a b))
        else 0 := by
  obtain ⟨q, B, hBX, hBS, hB⟩ := torus_deg2_homologous_of_iso hφ hψ hφX hψX hφψ hcX hcS hcC
  refine ⟨q, ?_⟩
  rw [period_eq_of_homologous_of_closedAlong hω hωX hBX hBS hB, torusComb, pn_period_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [pn_period_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs
  · rw [period_smul]
  · simp [period]

/-- For `OffDiagonalTest` forms on a smooth projective `X ≅ T^4` (e.g. an abelian surface
`E1 × E2`), the period of every smooth 2-cycle is a rational combination of the six torus periods,
with coefficients independent of the form. -/
theorem torus_offDiagonal_period_eq_of_iso {d : ℕ} (hX : SmoothProj n d X)
    (hφ : ∀ r : ℕ, ContDiff ℝ r φ) (hψ : ∀ r : ℕ, ContDiff ℝ r ψ)
    (hφX : Set.MapsTo φ t4_T4 X) (hψX : ∀ P ∈ X, ψ P ∈ t4_T4) (hφψ : ∀ P ∈ X, φ (ψ P) = P)
    {c : Chain (2 * 1) (HSpace n)} (hcX : ChainIn X c) (hcS : IsSmoothChain c)
    (hcC : boundary 1 c = 0) :
    ∃ q : Fin 4 → Fin 4 → ℚ, ∀ ω : AmbientForm (HSpace n) (2 * 1), OffDiagonalTest X d 1 ω →
      period ω c = ∑ a : Fin 4, ∑ b : Fin 4,
        if a < b then (q a b : ℂ) * period ω (pushChain φ (t4_torusCycle a b)) else 0 := by
  obtain ⟨q, B, hBX, hBS, hB⟩ := torus_deg2_homologous_of_iso hφ hψ hφX hψX hφψ hcX hcS hcC
  refine ⟨q, fun ω hω => ?_⟩
  rw [period_eq_of_homologous_of_closedAlong hω.1 (closedAlong_of_offDiagonalTest hX hω) hBX hBS hB,
    torusComb, pn_period_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [pn_period_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs
  · rw [period_smul]
  · simp [period]

end TorusTransfer


/-! ## Smoothness of pulled-back forms in every degree (Claude)

`pullbackFormN f ω x = ω (f x) ∘ (Df x, ..., Df x)` for `m`-forms. `contDiff_pullbackFormN`: smooth
`f`, smooth `ω` give a smooth pulled-back `m`-form. Route: embed alternating maps into continuous
multilinear maps (an isometry), compose there with Mathlib's continuous multilinear operator
`compContinuousLinearMapContinuousMultilinear` (smooth by `ContinuousMultilinearMap.contDiff`), and come
back with the normalised antisymmetrisation `altNormalize = (m!)⁻¹ • alternatization`, which is
bounded linear and is the identity on alternating maps. Linear pieces are made smooth through
`IsBoundedLinearMap.contDiff` (see the instance note in `PullbackForms`).
`period_pullbackFormN`: change of variables in every degree. -/

section PullbackFormsN

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {m : ℕ}

/-- The pull-back of an `m`-form along a map. -/
noncomputable def pullbackFormN (f : E → F) (ω : F → F [⋀^Fin m]→L[ℝ] ℂ) :
    E → E [⋀^Fin m]→L[ℝ] ℂ :=
  fun x => (ω (f x)).compContinuousLinearMap (fderiv ℝ f x)

lemma pullbackFormN_apply (f : E → F) (ω : F → F [⋀^Fin m]→L[ℝ] ℂ) (x : E) (v : Fin m → E) :
    pullbackFormN f ω x v = ω (f x) (fun i => fderiv ℝ f x (v i)) := rfl

lemma pullbackForm_eq_pullbackFormN (f : E → F) (ω : F → F [⋀^Fin 2]→L[ℝ] ℂ) :
    pullbackForm f ω = pullbackFormN f ω := rfl

/-- `(m!)⁻¹ • alternatization`: the identity on alternating maps. -/
noncomputable def altNormalize (g : ContinuousMultilinearMap ℝ (fun _ : Fin m => E) ℂ) :
    E [⋀^Fin m]→L[ℝ] ℂ :=
  ((Nat.factorial m : ℝ)⁻¹) • ContinuousMultilinearMap.alternatization g

lemma altNormalize_toMult (A : E [⋀^Fin m]→L[ℝ] ℂ) : altNormalize A.toContinuousMultilinearMap = A := by
  ext v
  have h := congrArg (fun a : E [⋀^Fin m]→ₗ[ℝ] ℂ => a v)
    (AlternatingMap.coe_alternatization A.toAlternatingMap)
  simp only [altNormalize, ContinuousAlternatingMap.smul_apply]
  have h2 : ContinuousMultilinearMap.alternatization A.toContinuousMultilinearMap v =
      (MultilinearMap.alternatization (A.toAlternatingMap : MultilinearMap ℝ (fun _ : Fin m => E) ℂ)) v := by
    rw [← ContinuousAlternatingMap.coe_toAlternatingMap,
      ContinuousMultilinearMap.alternatization_apply_toAlternatingMap]
  rw [h2, h]
  simp only [AlternatingMap.smul_apply, Fintype.card_fin, ContinuousAlternatingMap.coe_toAlternatingMap]
  rw [Complex.real_smul]
  have hf : (Nat.factorial m : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
  push_cast
  field_simp
  rw [nsmul_eq_mul]

lemma alternatization_norm_le (g : ContinuousMultilinearMap ℝ (fun _ : Fin m => E) ℂ) :
    ‖ContinuousMultilinearMap.alternatization g‖ ≤ (Nat.factorial m : ℝ) * ‖g‖ := by
  show ‖(ContinuousMultilinearMap.alternatization g).toContinuousMultilinearMap‖ ≤ _
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
  change ‖ContinuousMultilinearMap.alternatization g v‖ ≤ _
  rw [ContinuousMultilinearMap.alternatization_apply_apply]
  calc ‖∑ σ : Equiv.Perm (Fin m), Equiv.Perm.sign σ • g (v ∘ σ)‖
      ≤ ∑ σ : Equiv.Perm (Fin m), ‖Equiv.Perm.sign σ • g (v ∘ σ)‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin m), ‖g‖ * ∏ i, ‖v i‖ := by
        refine Finset.sum_le_sum fun σ _ => ?_
        have hs : ‖Equiv.Perm.sign σ • g (v ∘ σ)‖ = ‖g (v ∘ σ)‖ := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hs]
        calc ‖g (v ∘ σ)‖ ≤ ‖g‖ * ∏ i, ‖(v ∘ σ) i‖ := g.le_opNorm _
          _ = ‖g‖ * ∏ i, ‖v i‖ := by
            congr 1
            exact Equiv.prod_comp σ (fun i => ‖v i‖)
    _ = (Nat.factorial m : ℝ) * ‖g‖ * ∏ i, ‖v i‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
        ring

lemma altNormalize_isBounded :
    IsBoundedLinearMap ℝ (fun g : ContinuousMultilinearMap ℝ (fun _ : Fin m => E) ℂ => altNormalize g) := by
  refine ⟨⟨fun g h => ?_, fun c g => ?_⟩, ⟨1, one_pos, fun g => ?_⟩⟩
  · simp only [altNormalize, map_add, smul_add]
  · ext v
    simp only [altNormalize, ContinuousAlternatingMap.smul_apply,
      ContinuousMultilinearMap.alternatization_apply_apply, smul_apply,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [smul_comm (Equiv.Perm.sign σ) c, smul_comm (Nat.factorial m : ℝ)⁻¹ c]
  · rw [one_mul, altNormalize, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc (Nat.factorial m : ℝ)⁻¹ * ‖ContinuousMultilinearMap.alternatization g‖
        ≤ (Nat.factorial m : ℝ)⁻¹ * ((Nat.factorial m : ℝ) * ‖g‖) :=
          mul_le_mul_of_nonneg_left (alternatization_norm_le g) (by positivity)
      _ = ‖g‖ := by
          have : (Nat.factorial m : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
          field_simp

lemma toMult_isBounded :
    IsBoundedLinearMap ℝ (fun A : F [⋀^Fin m]→L[ℝ] ℂ => A.toContinuousMultilinearMap) :=
  ⟨⟨fun _ _ => rfl, fun _ _ => rfl⟩, ⟨1, one_pos, fun A => by rw [one_mul]; rfl⟩⟩

/-- Smooth maps pull smooth `m`-forms back to smooth `m`-forms. -/
theorem contDiff_pullbackFormN {f : E → F} {ω : F → F [⋀^Fin m]→L[ℝ] ℂ}
    (hf : ∀ r : ℕ, ContDiff ℝ r f) (hω : ∀ r : ℕ, ContDiff ℝ r ω) (r : ℕ) :
    ContDiff ℝ r (pullbackFormN f ω) := by
  have hL : ContDiff ℝ r (fderiv ℝ f) := (hf (r + 1)).fderiv_right (by push_cast; exact le_rfl)
  let CM := ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
    (fun _ : Fin m => E) (fun _ : Fin m => F) ℂ
  have hCM : ContDiff ℝ r (ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
      (fun _ : Fin m => E) (fun _ : Fin m => F) ℂ) := ContinuousMultilinearMap.contDiff _
  have hC : ContDiff ℝ r (fun x => CM (fun _ => fderiv ℝ f x)) :=
    hCM.comp (contDiff_pi.2 fun _ => hL)
  have hW : ContDiff ℝ r (fun x => (ω (f x)).toContinuousMultilinearMap) :=
    (toMult_isBounded (F := F)).contDiff.comp ((hω r).comp (hf r))
  have h := (altNormalize_isBounded (E := E)).contDiff.comp (hC.clm_apply hW)
  convert h using 1
  funext x
  show (ω (f x)).compContinuousLinearMap (fderiv ℝ f x) = _
  conv_lhs => rw [← altNormalize_toMult ((ω (f x)).compContinuousLinearMap (fderiv ℝ f x))]
  rfl

end PullbackFormsN

/-! ### Change of variables for periods, every degree -/

lemma simplexPeriod_pullbackFormN {n k m : ℕ} {ω : AmbientForm (HSpace n) m}
    {f : C(HSpace k, HSpace n)} (hf : ∀ r : ℕ, ContDiff ℝ r f) {s : Simplex m (HSpace k)}
    (hs : IsSmoothSimplex s) :
    simplexPeriod (pullbackFormN f ω) s = simplexPeriod ω (pushSimplex f s) := by
  let g := simplexExtension s
  have hg_eq : g = Classical.choose hs := by simp [g, simplexExtension, hs]
  have hspec := Classical.choose_spec hs
  have hg_cd : ∀ r : ℕ, ContDiff ℝ r g := by rw [hg_eq]; exact hspec.1
  have hgs : ∀ t : BarySimplex m, g (fun i => t.val i.succ) = s t := by rw [hg_eq]; exact hspec.2
  rw [simplexPeriod_eq_of_extension ω (g := fun u => f (g u))
    (fun r => (hf r).comp (hg_cd r))
    (fun t => by simp only [pushSimplex, ContinuousMap.comp_apply]; rw [hgs])]
  show ∫ t in S_wp_hodge_conjecture.stdSimplex m,
    pullbackFormN f ω (g t) (fun i => fderiv ℝ g t (Pi.single i (1 : ℝ))) = _
  refine setIntegral_congr_fun (measurableSet_stdSimplex m) fun t _ => ?_
  have hfd : fderiv ℝ (fun u => f (g u)) t = (fderiv ℝ f (g t)).comp (fderiv ℝ g t) :=
    fderiv_comp t (((hf 1).differentiable one_ne_zero) (g t))
      (((hg_cd 1).differentiable one_ne_zero) t)
  simp only [hfd, ContinuousLinearMap.comp_apply, pullbackFormN_apply]

/-- Change of variables in every degree: `period (f^* ω) c = period ω (f_# c)` for smooth `c`. -/
theorem period_pullbackFormN {n k m : ℕ} {ω : AmbientForm (HSpace n) m}
    {f : C(HSpace k, HSpace n)} (hf : ∀ r : ℕ, ContDiff ℝ r f) {c : Chain m (HSpace k)}
    (hc : IsSmoothChain c) : period (pullbackFormN f ω) c = period ω (pushChain f c) := by
  have hsum : c = ∑ s ∈ c.support, (c s) • Finsupp.single s (1 : ℚ) := by
    conv_lhs => rw [← Finsupp.sum_single c]
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp [Finsupp.smul_single]
  rw [hsum, map_sum, pn_period_sum, pn_period_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [map_smul, period_smul, period_smul, pushChain_single, pn_period_single, pn_period_single,
    simplexPeriod_pullbackFormN hf (hc s (Finsupp.mem_support_iff.1 hs))]


/-! ## Segre products (Claude)

`segre P Q` is the Segre embedding written on projectors: for `P = projPt z`, `Q = projPt w`,
`segre P Q = projPt (z ⊗ w)` (`segre_projPt`). It is polynomial in `(P, Q)`, and the partial traces
`segrePr1`, `segrePr2` (linear) recover the factors whenever the other factor has trace one
(`segrePr1_segre`, `segrePr2_segre`), in particular on projective points. -/

section Segre

variable {a b : ℕ}

/-- Index equivalence `Fin (a+1) × Fin (b+1) ≃ Fin (a*b+a+b+1)`. -/
def segreIdx (a b : ℕ) : Fin (a + 1) × Fin (b + 1) ≃ Fin (a * b + a + b + 1) :=
  finProdFinEquiv.trans (finCongr (by ring))

/-- The Segre product of two points of `HSpace a`, `HSpace b`. -/
noncomputable def segre (P : HSpace a) (Q : HSpace b) : HSpace (a * b + a + b) :=
  fun ij => P (((segreIdx a b).symm ij.1).1, ((segreIdx a b).symm ij.2).1) *
    Q (((segreIdx a b).symm ij.1).2, ((segreIdx a b).symm ij.2).2)

/-- The trace of a point of `HSpace a`. -/
def hTr (P : HSpace a) : ℂ := ∑ j, P (j, j)

/-- First partial trace. -/
def segrePr1 (S : HSpace (a * b + a + b)) : HSpace a :=
  fun ik => ∑ j : Fin (b + 1), S (segreIdx a b (ik.1, j), segreIdx a b (ik.2, j))

/-- Second partial trace. -/
def segrePr2 (S : HSpace (a * b + a + b)) : HSpace b :=
  fun jl => ∑ i : Fin (a + 1), S (segreIdx a b (i, jl.1), segreIdx a b (i, jl.2))

lemma segre_apply_idx (P : HSpace a) (Q : HSpace b) (x y : Fin (a + 1) × Fin (b + 1)) :
    segre P Q (segreIdx a b x, segreIdx a b y) = P (x.1, y.1) * Q (x.2, y.2) := by
  simp [segre]

lemma segrePr1_segre (P : HSpace a) (Q : HSpace b) : segrePr1 (segre P Q) = hTr Q • P := by
  funext ik
  simp only [segrePr1, segre_apply_idx, hTr, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

lemma segrePr2_segre (P : HSpace a) (Q : HSpace b) : segrePr2 (segre P Q) = hTr P • Q := by
  funext jl
  simp only [segrePr2, segre_apply_idx, hTr, Pi.smul_apply, smul_eq_mul, ← Finset.sum_mul]

lemma hTr_projPt {n : ℕ} {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) : hTr (projPt z) = 1 := by
  have hN : (∑ j, z j * star (z j)) ≠ 0 := by
    intro h0
    apply hz
    funext j
    have hc : ∀ k, z k * star (z k) = ((Complex.normSq (z k) : ℝ) : ℂ) := fun k => by
      rw [Complex.star_def, Complex.mul_conj]
    simp only [hc] at h0
    rw [← Complex.ofReal_sum, Complex.ofReal_eq_zero] at h0
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Complex.normSq_nonneg (z k))).1 h0 j
      (Finset.mem_univ _)
    simpa using this
  simp only [hTr, projPt, ← Finset.sum_div]
  exact div_self hN

/-- The tensor product of two coordinate vectors. -/
def segreVec (z : Fin (a + 1) → ℂ) (w : Fin (b + 1) → ℂ) : Fin (a * b + a + b + 1) → ℂ :=
  fun k => z ((segreIdx a b).symm k).1 * w ((segreIdx a b).symm k).2

lemma segre_projPt (z : Fin (a + 1) → ℂ) (w : Fin (b + 1) → ℂ) :
    segre (projPt z) (projPt w) = projPt (segreVec z w) := by
  have hden : (∑ k, segreVec z w k * star (segreVec z w k)) =
      (∑ i, z i * star (z i)) * ∑ j, w j * star (w j) := by
    rw [← (segreIdx a b).sum_comp, Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [segreVec, Equiv.symm_apply_apply, star_mul']
    ring
  funext ij
  rw [show projPt (segreVec z w) ij = segreVec z w ij.1 * star (segreVec z w ij.2) /
    (∑ k, segreVec z w k * star (segreVec z w k)) from rfl, hden]
  simp only [segre, projPt, segreVec, star_mul']
  rw [div_mul_div_comm]
  ring

lemma contDiff_segre (r : ℕ) :
    ContDiff ℝ r (fun p : HSpace a × HSpace b => segre p.1 p.2) := by
  refine contDiff_pi.2 fun ij => ?_
  simp only [segre]
  exact ((contDiff_apply ℝ ℂ _).comp contDiff_fst).mul ((contDiff_apply ℝ ℂ _).comp contDiff_snd)

lemma contDiff_segrePr1 (r : ℕ) : ContDiff ℝ r (segrePr1 (a := a) (b := b)) :=
  contDiff_pi.2 fun _ => ContDiff.sum fun _ _ => contDiff_apply ℝ ℂ _

lemma contDiff_segrePr2 (r : ℕ) : ContDiff ℝ r (segrePr2 (a := a) (b := b)) :=
  contDiff_pi.2 fun _ => ContDiff.sum fun _ _ => contDiff_apply ℝ ℂ _

end Segre

/-! ### Products of torus parametrisations through the Segre embedding

If `φ₁ : T² → C₁ ⊆ HSpace a` and `φ₂ : T² → C₂ ⊆ HSpace b` have left inverses `ψ₁`, `ψ₂` on `C₁`, `C₂`
(points of trace one, e.g. projective points), then `Φ u = segre (φ₁ (u₀,u₁)) (φ₂ (u₂,u₃))` and
`Ψ S = (ψ₁ (segrePr1 S), ψ₂ (segrePr2 S))` give the same data for `T⁴` and the Segre product
`segreProd C₁ C₂ ⊆ HSpace (a*b+a+b)`. Smoothness and continuity are inherited
(`segreProd_torus_data`, `segreProd_torus_data_continuous`), so `E₁ × E₂` reduces to the single
factors `T² ≅ Eᵢ` (`segreProd_offDiagonal_period_eq`). -/

section SegreProd

variable {a b : ℕ}

/-- The real 2-torus in `Fin 2 → ℂ`. -/
def segreT2 : Set (Fin 2 → ℂ) := {v | ∀ i : Fin 2, ‖v i‖ = 1}

/-- First and last two coordinates of a point of `Fin 4 → ℂ`, and their concatenation. -/
def t4L (u : Fin 4 → ℂ) : Fin 2 → ℂ := ![u 0, u 1]
def t4R (u : Fin 4 → ℂ) : Fin 2 → ℂ := ![u 2, u 3]
def t4Join (v w : Fin 2 → ℂ) : Fin 4 → ℂ := ![v 0, v 1, w 0, w 1]

lemma t4L_mem {u : Fin 4 → ℂ} (hu : u ∈ t4_T4) : t4L u ∈ segreT2 := by
  intro i; fin_cases i <;> simp [t4L, hu 0, hu 1]

lemma t4R_mem {u : Fin 4 → ℂ} (hu : u ∈ t4_T4) : t4R u ∈ segreT2 := by
  intro i; fin_cases i <;> simp [t4R, hu 2, hu 3]

lemma t4Join_mem {v w : Fin 2 → ℂ} (hv : v ∈ segreT2) (hw : w ∈ segreT2) :
    t4Join v w ∈ t4_T4 := by
  intro i; fin_cases i <;> simp [t4Join, hv 0, hv 1, hw 0, hw 1]

lemma contDiff_t4L (r : ℕ) : ContDiff ℝ r t4L :=
  contDiff_pi.2 fun i => by fin_cases i <;> exact contDiff_apply ℝ ℂ _

lemma contDiff_t4R (r : ℕ) : ContDiff ℝ r t4R :=
  contDiff_pi.2 fun i => by fin_cases i <;> exact contDiff_apply ℝ ℂ _

lemma contDiff_t4Join (r : ℕ) : ContDiff ℝ r (fun p : (Fin 2 → ℂ) × (Fin 2 → ℂ) => t4Join p.1 p.2) :=
  contDiff_pi.2 fun i => by
    fin_cases i
    · exact (show ContDiff ℝ r fun p : (Fin 2 → ℂ) × (Fin 2 → ℂ) => p.1 0 from
        (contDiff_apply ℝ ℂ (0 : Fin 2)).comp contDiff_fst)
    · exact (show ContDiff ℝ r fun p : (Fin 2 → ℂ) × (Fin 2 → ℂ) => p.1 1 from
        (contDiff_apply ℝ ℂ (1 : Fin 2)).comp contDiff_fst)
    · exact (show ContDiff ℝ r fun p : (Fin 2 → ℂ) × (Fin 2 → ℂ) => p.2 0 from
        (contDiff_apply ℝ ℂ (0 : Fin 2)).comp contDiff_snd)
    · exact (show ContDiff ℝ r fun p : (Fin 2 → ℂ) × (Fin 2 → ℂ) => p.2 1 from
        (contDiff_apply ℝ ℂ (1 : Fin 2)).comp contDiff_snd)

/-- The Segre product of two subsets. -/
def segreProd (C₁ : Set (HSpace a)) (C₂ : Set (HSpace b)) : Set (HSpace (a * b + a + b)) :=
  Set.image2 segre C₁ C₂

/-- The product parametrisation. -/
noncomputable def segreProdPhi (φ₁ : (Fin 2 → ℂ) → HSpace a) (φ₂ : (Fin 2 → ℂ) → HSpace b) :
    (Fin 4 → ℂ) → HSpace (a * b + a + b) :=
  fun u => segre (φ₁ (t4L u)) (φ₂ (t4R u))

/-- The product inverse. -/
noncomputable def segreProdPsi (ψ₁ : HSpace a → (Fin 2 → ℂ)) (ψ₂ : HSpace b → (Fin 2 → ℂ)) :
    HSpace (a * b + a + b) → (Fin 4 → ℂ) :=
  fun S => t4Join (ψ₁ (segrePr1 S)) (ψ₂ (segrePr2 S))

variable {C₁ : Set (HSpace a)} {C₂ : Set (HSpace b)}
  {φ₁ : (Fin 2 → ℂ) → HSpace a} {φ₂ : (Fin 2 → ℂ) → HSpace b}
  {ψ₁ : HSpace a → (Fin 2 → ℂ)} {ψ₂ : HSpace b → (Fin 2 → ℂ)}

/-- The set-theoretic part: `Φ` maps `T⁴` into the product, `Ψ` maps the product into `T⁴`,
and `Φ ∘ Ψ = id` on the product. -/
theorem segreProd_maps (hφ₁ : Set.MapsTo φ₁ segreT2 C₁) (hφ₂ : Set.MapsTo φ₂ segreT2 C₂)
    (hψ₁ : Set.MapsTo ψ₁ C₁ segreT2) (hψ₂ : Set.MapsTo ψ₂ C₂ segreT2)
    (hφψ₁ : ∀ P ∈ C₁, φ₁ (ψ₁ P) = P) (hφψ₂ : ∀ Q ∈ C₂, φ₂ (ψ₂ Q) = Q)
    (htr₁ : ∀ P ∈ C₁, hTr P = 1) (htr₂ : ∀ Q ∈ C₂, hTr Q = 1) :
    Set.MapsTo (segreProdPhi φ₁ φ₂) t4_T4 (segreProd C₁ C₂) ∧
      (∀ S ∈ segreProd C₁ C₂, segreProdPsi ψ₁ ψ₂ S ∈ t4_T4) ∧
      ∀ S ∈ segreProd C₁ C₂, segreProdPhi φ₁ φ₂ (segreProdPsi ψ₁ ψ₂ S) = S := by
  refine ⟨fun u hu => ⟨_, hφ₁ (t4L_mem hu), _, hφ₂ (t4R_mem hu), rfl⟩, ?_, ?_⟩
  · rintro _ ⟨P, hP, Q, hQ, rfl⟩
    simp only [segreProdPsi, segrePr1_segre, segrePr2_segre, htr₁ P hP, htr₂ Q hQ, one_smul]
    exact t4Join_mem (hψ₁ hP) (hψ₂ hQ)
  · rintro _ ⟨P, hP, Q, hQ, rfl⟩
    have hL : ∀ v w : Fin 2 → ℂ, t4L (t4Join v w) = v := fun v w => by
      funext i; fin_cases i <;> rfl
    have hR : ∀ v w : Fin 2 → ℂ, t4R (t4Join v w) = w := fun v w => by
      funext i; fin_cases i <;> rfl
    simp only [segreProdPhi, segreProdPsi, segrePr1_segre, segrePr2_segre, htr₁ P hP,
      htr₂ Q hQ, one_smul, hL, hR, hφψ₁ P hP, hφψ₂ Q hQ]

lemma segreProdPhi_contDiff (hφ₁ : ∀ r : ℕ, ContDiff ℝ r φ₁) (hφ₂ : ∀ r : ℕ, ContDiff ℝ r φ₂)
    (r : ℕ) : ContDiff ℝ r (segreProdPhi φ₁ φ₂) :=
  (contDiff_segre r).comp (((hφ₁ r).comp (contDiff_t4L r)).prodMk ((hφ₂ r).comp (contDiff_t4R r)))

lemma segreProdPsi_contDiff (hψ₁ : ∀ r : ℕ, ContDiff ℝ r ψ₁) (hψ₂ : ∀ r : ℕ, ContDiff ℝ r ψ₂)
    (r : ℕ) : ContDiff ℝ r (segreProdPsi ψ₁ ψ₂) :=
  (contDiff_t4Join r).comp (((hψ₁ r).comp (contDiff_segrePr1 r)).prodMk
    ((hψ₂ r).comp (contDiff_segrePr2 r)))

lemma segreProdPhi_continuous (hφ₁ : Continuous φ₁) (hφ₂ : Continuous φ₂) :
    Continuous (segreProdPhi φ₁ φ₂) :=
  (contDiff_segre 0).continuous.comp ((hφ₁.comp (contDiff_t4L 0).continuous).prodMk
    (hφ₂.comp (contDiff_t4R 0).continuous))

lemma segreProdPsi_continuous (hψ₁ : Continuous ψ₁) (hψ₂ : Continuous ψ₂) :
    Continuous (segreProdPsi ψ₁ ψ₂) :=
  (contDiff_t4Join 0).continuous.comp ((hψ₁.comp (contDiff_segrePr1 0).continuous).prodMk
    (hψ₂.comp (contDiff_segrePr2 0).continuous))

end SegreProd

section SegreProdPeriods

variable {a b : ℕ} {C₁ : Set (HSpace a)} {C₂ : Set (HSpace b)}
  {φ₁ : (Fin 2 → ℂ) → HSpace a} {φ₂ : (Fin 2 → ℂ) → HSpace b}
  {ψ₁ : HSpace a → (Fin 2 → ℂ)} {ψ₂ : HSpace b → (Fin 2 → ℂ)}

/-- The product parametrisation as a bundled continuous map. -/
noncomputable def segreProdPhiC (hφ₁ : Continuous φ₁) (hφ₂ : Continuous φ₂) :
    C(Fin 4 → ℂ, HSpace (a * b + a + b)) :=
  ⟨segreProdPhi φ₁ φ₂, segreProdPhi_continuous hφ₁ hφ₂⟩

/-- `E₁ × E₂` from its factors: if each `Cᵢ` is smoothly parametrised by `T²` with a smooth left
inverse, then on a smooth projective Segre product every smooth 2-cycle has, against every
`OffDiagonalTest` form, the period of a rational combination of the six product torus cycles. -/
theorem segreProd_offDiagonal_period_eq {d : ℕ}
    (hX : SmoothProj (a * b + a + b) d (segreProd C₁ C₂))
    (hφ₁ : ∀ r : ℕ, ContDiff ℝ r φ₁) (hφ₂ : ∀ r : ℕ, ContDiff ℝ r φ₂)
    (hψ₁ : ∀ r : ℕ, ContDiff ℝ r ψ₁) (hψ₂ : ∀ r : ℕ, ContDiff ℝ r ψ₂)
    (hm₁ : Set.MapsTo φ₁ segreT2 C₁) (hm₂ : Set.MapsTo φ₂ segreT2 C₂)
    (hn₁ : Set.MapsTo ψ₁ C₁ segreT2) (hn₂ : Set.MapsTo ψ₂ C₂ segreT2)
    (hφψ₁ : ∀ P ∈ C₁, φ₁ (ψ₁ P) = P) (hφψ₂ : ∀ Q ∈ C₂, φ₂ (ψ₂ Q) = Q)
    (htr₁ : ∀ P ∈ C₁, hTr P = 1) (htr₂ : ∀ Q ∈ C₂, hTr Q = 1)
    {c : Chain (2 * 1) (HSpace (a * b + a + b))} (hcX : ChainIn (segreProd C₁ C₂) c)
    (hcS : IsSmoothChain c) (hcC : boundary 1 c = 0) :
    ∃ q : Fin 4 → Fin 4 → ℚ, ∀ ω : AmbientForm (HSpace (a * b + a + b)) (2 * 1),
      OffDiagonalTest (segreProd C₁ C₂) d 1 ω →
        period ω c = ∑ i : Fin 4, ∑ j : Fin 4, if i < j then (q i j : ℂ) *
          period ω (pushChain (segreProdPhiC ((hφ₁ 0).continuous) ((hφ₂ 0).continuous))
            (t4_torusCycle i j)) else 0 := by
  obtain ⟨h1, h2, h3⟩ := segreProd_maps hm₁ hm₂ hn₁ hn₂ hφψ₁ hφψ₂ htr₁ htr₂
  let Ψ : C(HSpace (a * b + a + b), Fin 4 → ℂ) :=
    ⟨segreProdPsi ψ₁ ψ₂, (segreProdPsi_contDiff hψ₁ hψ₂ 0).continuous⟩
  exact torus_offDiagonal_period_eq_of_iso (ψ := Ψ) hX (segreProdPhi_contDiff hφ₁ hφ₂)
    (segreProdPsi_contDiff hψ₁ hψ₂) h1 h2 h3 hcX hcS hcC

end SegreProdPeriods


/-! ## Topological T^4 Homology Transfer & Smooth Cycle Replacement

Extends `t4_torus_h2_span` and `TorusTransfer` to purely topological (`ContinuousOn`)
homeomorphisms `φ : t4_T4 ↔ X : ψ` without requiring smooth ambient extensions of `φ` or `ψ`. -/

section T4HomeoTransfer

private lemma th_chainIn_add {k : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E}
    {a b : Chain k E} (ha : ChainIn X a) (hb : ChainIn X b) : ChainIn X (a + b) :=
  (chain_mem_supported_iff {s : Simplex k E | ∀ t, s t ∈ X} (a + b)).1
    (Submodule.add_mem _
      ((chain_mem_supported_iff {s : Simplex k E | ∀ t, s t ∈ X} a).2 ha)
      ((chain_mem_supported_iff {s : Simplex k E | ∀ t, s t ∈ X} b).2 hb))

private lemma th_chainIn_neg {k : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E}
    {a : Chain k E} (ha : ChainIn X a) : ChainIn X (-a) :=
  (chain_mem_supported_iff {s : Simplex k E | ∀ t, s t ∈ X} (-a)).1
    (Submodule.neg_mem _
      ((chain_mem_supported_iff {s : Simplex k E | ∀ t, s t ∈ X} a).2 ha))

private lemma th_sdChain_iterate_zero {k : ℕ} {E : Type*} [TopologicalSpace E] (N : ℕ) :
    (sdChain k E)^[N] (0 : Chain k E) = 0 := by
  induction N with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, map_zero]

private lemma th_smooth_homologous_cycle_of_retract {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Set E}
    (r : C(E, E)) {ε : ℝ} (hε : 0 < ε) (hr_cd : ∀ k : ℕ, ContDiff ℝ k r)
    (hr_id : ∀ x ∈ X, r x = x) (hr_mem : ∀ x ∈ X, ∀ y : E, ‖y - x‖ < ε → r y ∈ X)
    {c : Chain (m + 1) E} (hcX : ChainIn X c) (hcC : boundary m c = 0) :
    ∃ (c' : Chain (m + 1) E) (B : Chain (m + 2) E),
      ChainIn X c' ∧ IsSmoothChain c' ∧ boundary m c' = 0 ∧
      ChainIn X B ∧ boundary (m + 1) B = c - c' := by
  obtain ⟨N, hN⟩ := exists_sdChain_iterate_small c hε
  let cN : Chain (m + 1) E := (sdChain (m + 1) E)^[N] c
  let c' : Chain (m + 1) E := smoothSnapChain r cN
  let B : Chain (m + 2) E := -(sdHomIter (m + 1) E N c + snapHomotopy r cN)
  have hcN_small : SmallChain ε cN := fun s' hs' t t' => hN s' hs' t t'
  have hcN_X : ChainIn X cN := chainIn_sdChain_iterate hcX
  have hcN_bd : boundary m cN = 0 := by
    dsimp only [cN]
    rw [boundary_sdChain_iterate, hcC, th_sdChain_iterate_zero]
  have hc'X : ChainIn X c' := chainIn_smoothSnapChain hcN_X hcN_small hr_mem
  have hc'S : IsSmoothChain c' := isSmoothChain_smoothSnapChain hr_cd cN
  have hc'C : boundary m c' = 0 := by
    dsimp only [c']
    rw [boundary_smoothSnapChain, hcN_bd, map_zero]
  have hBX : ChainIn X B :=
    th_chainIn_neg (th_chainIn_add (chainIn_sdHomIter hcX)
      (chainIn_snapHomotopy hcN_X hcN_small hr_mem))
  have hT : boundary (m + 1) (sdHomIter (m + 1) E N c) = cN - c := by
    have h := boundary_sdHomIter N c
    rwa [hcC, map_zero, add_zero] at h
  have hK : boundary (m + 1) (snapHomotopy r cN) = c' - cN := by
    have h := boundary_snapHomotopy r cN
    rwa [hcN_bd, map_zero, add_zero, pushChain_eq_self_of_chainIn hcN_X hr_id] at h
  have hBbd : boundary (m + 1) B = c - c' := by
    dsimp only [B]
    rw [map_neg, map_add, hT, hK]
    abel
  exact ⟨c', B, hc'X, hc'S, hc'C, hBX, hBbd⟩

/-- Every continuous cycle in a smooth projective variety `X` is continuously homologous in `X`
to a smooth cycle in `X`. -/
theorem exists_smooth_homologous_cycle {n d m : ℕ} {X : Set (HSpace n)}
    (hX : SmoothProj n d X) {c : Chain (m + 1) (HSpace n)}
    (hcX : ChainIn X c) (hcC : boundary m c = 0) :
    ∃ (c' : Chain (m + 1) (HSpace n)) (B : Chain (m + 2) (HSpace n)),
      ChainIn X c' ∧ IsSmoothChain c' ∧ boundary m c' = 0 ∧
      ChainIn X B ∧ boundary (m + 1) B = c - c' := by
  obtain ⟨r, ε, hε, hr_cd, hr_id, hr_mem⟩ := exists_smooth_retraction hX
  let rC : C(HSpace n, HSpace n) := ⟨r, (hr_cd 0).continuous⟩
  exact th_smooth_homologous_cycle_of_retract rC hε hr_cd hr_id hr_mem hcX hcC

/-! ### Smooth neighborhood retraction onto `t4_T4` and continuous `H_2(t4_T4)` -/

noncomputable def t4h_denom (z : ℂ) : ℝ :=
  Complex.normSq z + Real.smoothTransition (2 - 8 * Complex.normSq z)

lemma t4h_denom_pos (z : ℂ) : 0 < t4h_denom z := by
  unfold t4h_denom
  rcases le_or_gt (Complex.normSq z) (1 / 8) with h | h
  · have h1 : (1 : ℝ) ≤ 2 - 8 * Complex.normSq z := by linarith
    rw [Real.smoothTransition.one_of_one_le h1]
    linarith [Complex.normSq_nonneg z]
  · linarith [Real.smoothTransition.nonneg (2 - 8 * Complex.normSq z)]

lemma t4h_denom_eq_normSq {z : ℂ} (hz : 1 / 2 ≤ ‖z‖) : t4h_denom z = ‖z‖ ^ 2 := by
  have hns : Complex.normSq z = ‖z‖ ^ 2 := Complex.normSq_eq_norm_sq z
  have hsq : (1 / 4 : ℝ) ≤ ‖z‖ ^ 2 := by nlinarith
  have hle : 2 - 8 * Complex.normSq z ≤ 0 := by rw [hns]; linarith
  rw [t4h_denom, Real.smoothTransition.zero_of_nonpos hle, add_zero, hns]

lemma t4h_contDiff_denom (r : ℕ) : ContDiff ℝ r t4h_denom := by
  have hns : ContDiff ℝ r (fun z : ℂ => Complex.normSq z) := by
    have heq : (fun z : ℂ => Complex.normSq z) = fun z => z.re ^ 2 + z.im ^ 2 := by
      ext z; simp [Complex.normSq_apply, sq]
    rw [heq]
    exact (Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)
  have htr : ContDiff ℝ r (fun z : ℂ => Real.smoothTransition (2 - 8 * Complex.normSq z)) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul hns))
  exact hns.add htr

noncomputable def t4h_retract1 (z : ℂ) : ℂ :=
  ((Real.sqrt (t4h_denom z))⁻¹ : ℝ) • z

lemma t4h_contDiff_retract1 (r : ℕ) : ContDiff ℝ r t4h_retract1 := by
  rw [contDiff_iff_contDiffAt]
  intro z
  have hpos : 0 < t4h_denom z := t4h_denom_pos z
  have hsqrt : ContDiffAt ℝ r (fun w : ℂ => Real.sqrt (t4h_denom w)) z :=
    ((t4h_contDiff_denom r).contDiffAt).sqrt hpos.ne'
  have hinv : ContDiffAt ℝ r (fun w : ℂ => (Real.sqrt (t4h_denom w))⁻¹) z :=
    hsqrt.inv (Real.sqrt_pos.2 hpos).ne'
  exact hinv.smul contDiffAt_id

lemma t4h_retract1_self {z : ℂ} (hz : ‖z‖ = 1) : t4h_retract1 z = z := by
  have hge : 1 / 2 ≤ ‖z‖ := by linarith
  simp [t4h_retract1, t4h_denom_eq_normSq hge, hz]

lemma t4h_norm_retract1 {z : ℂ} (hz : 1 / 2 ≤ ‖z‖) : ‖t4h_retract1 z‖ = 1 := by
  have hzpos : 0 < ‖z‖ := by linarith
  simp only [t4h_retract1, norm_smul, Real.norm_eq_abs, abs_inv,
    t4h_denom_eq_normSq hz, Real.sqrt_sq (norm_nonneg z), abs_of_nonneg (norm_nonneg z)]
  exact inv_mul_cancel₀ hzpos.ne'

noncomputable def t4h_retract_fun (z : Fin 4 → ℂ) : Fin 4 → ℂ :=
  fun i => t4h_retract1 (z i)

lemma t4h_contDiff_retract (r : ℕ) : ContDiff ℝ r t4h_retract_fun :=
  contDiff_pi.2 fun i => (t4h_contDiff_retract1 r).comp (contDiff_apply ℝ ℂ i)

noncomputable def t4h_retract : C(Fin 4 → ℂ, Fin 4 → ℂ) :=
  ⟨t4h_retract_fun, (t4h_contDiff_retract 0).continuous⟩

lemma t4h_retract_self {x : Fin 4 → ℂ} (hx : x ∈ t4_T4) : t4h_retract x = x := by
  ext i
  exact t4h_retract1_self (hx i)

lemma t4h_retract_mem {x : Fin 4 → ℂ} (hx : x ∈ t4_T4) {y : Fin 4 → ℂ} (hy : ‖y - x‖ < 1 / 2) :
    t4h_retract y ∈ t4_T4 := by
  intro i
  have hi : ‖y i - x i‖ < 1 / 2 := (norm_le_pi_norm (y - x) i).trans_lt hy
  have hxi : ‖x i‖ = 1 := hx i
  have hyi : 1 / 2 ≤ ‖y i‖ := by
    have htri : ‖x i‖ ≤ ‖x i - y i‖ + ‖y i‖ := by
      simpa [sub_add_cancel] using norm_add_le (x i - y i) (y i)
    rw [norm_sub_rev, hxi] at htri
    linarith
  exact t4h_norm_retract1 hyi

/-- Every continuous 2-cycle in `t4_T4` is continuously homologous in `t4_T4` to a rational
combination of the six coordinate 2-tori `t4_torusCycle a b`. -/
theorem t4_torus_h2_span_continuous {c : Chain 2 (Fin 4 → ℂ)}
    (hcX : ChainIn t4_T4 c) (hcC : boundary 1 c = 0) :
    ∃ (q : Fin 4 → Fin 4 → ℚ) (B : Chain 3 (Fin 4 → ℂ)),
      ChainIn t4_T4 B ∧
      boundary 2 B = c - ∑ a : Fin 4, ∑ b : Fin 4, if a < b then q a b • t4_torusCycle a b else 0 := by
  obtain ⟨cS, B₁, hcSX, hcSS, hcSC, hB₁X, hB₁bd⟩ :=
    th_smooth_homologous_cycle_of_retract t4h_retract (ε := 1 / 2) (by norm_num)
      t4h_contDiff_retract (fun x hx => t4h_retract_self hx)
      (fun x hx y hy => t4h_retract_mem hx hy) hcX hcC
  obtain ⟨q, B₂, hB₂X, _, hB₂bd⟩ := t4_torus_h2_span hcSX hcSS hcSC
  refine ⟨q, B₁ + B₂, th_chainIn_add hB₁X hB₂X, ?_⟩
  rw [map_add, hB₁bd, hB₂bd]
  abel

/-! ### Pushforward along maps continuous only on `X` (`pushChainOn`) -/

noncomputable def pushSimplexOn {k : ℕ} {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (X : Set E) (f : E → F) (hf : ContinuousOn f X) (s : Simplex k E) : Simplex k F := by
  classical
  exact if hs : ∀ t, s t ∈ X then
    ⟨fun t => f (s t), hf.comp_continuous s.continuous hs⟩
  else
    ContinuousMap.const (BarySimplex k) (f (s (_root_.stdSimplex.vertex 0)))

lemma th_pushSimplexOn_eq {k : ℕ} {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {X : Set E} {f : E → F} {hf : ContinuousOn f X} {s : Simplex k E} (hs : ∀ t, s t ∈ X)
    (t : BarySimplex k) :
    pushSimplexOn X f hf s t = f (s t) := by
  simp [pushSimplexOn, dif_pos hs]

lemma th_simplexFace_pushSimplexOn {m : ℕ} {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {X : Set E} {f : E → F} {hf : ContinuousOn f X} {s : Simplex (m + 1) E} (hs : ∀ t, s t ∈ X)
    (i : Fin (m + 2)) :
    simplexFace (pushSimplexOn X f hf s) i = pushSimplexOn X f hf (simplexFace s i) := by
  ext t
  have hface : ∀ u, simplexFace s i u ∈ X := fun u => hs (_root_.stdSimplex.map i.succAbove u)
  rw [simplexFace, ContinuousMap.comp_apply, th_pushSimplexOn_eq hs, th_pushSimplexOn_eq hface]
  rfl

/-- Pushforward of singular chains along a map `f` that only needs to be continuous on `X`. -/
noncomputable def pushChainOn {k : ℕ} {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (X : Set E) (f : E → F) (hf : ContinuousOn f X) : Chain k E →ₗ[ℚ] Chain k F :=
  Finsupp.lmapDomain ℚ ℚ (pushSimplexOn X f hf)

lemma pushChainOn_single {k : ℕ} {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (X : Set E) (f : E → F) (hf : ContinuousOn f X) (s : Simplex k E) (q : ℚ) :
    pushChainOn X f hf (Finsupp.single s q) = Finsupp.single (pushSimplexOn X f hf s) q := by
  simp [pushChainOn]

private lemma th_chain_eq_sum_support {k : ℕ} {E : Type*} [TopologicalSpace E] (c : Chain k E) :
    c = ∑ s ∈ c.support, (c s) • Finsupp.single s (1 : ℚ) := by
  conv_lhs => rw [← Finsupp.sum_single c]
  rw [Finsupp.sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp [Finsupp.smul_single]

theorem chainIn_pushChainOn {k : ℕ} {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {X : Set E} {Y : Set F} {f : E → F} {hf : ContinuousOn f X} (hfY : Set.MapsTo f X Y)
    {c : Chain k E} (hcX : ChainIn X c) :
    ChainIn Y (pushChainOn X f hf c) := by
  refine (chain_mem_supported_iff {s : Simplex k F | ∀ t, s t ∈ Y} _).1 ?_
  rw [th_chain_eq_sum_support c, map_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  have hne : c s ≠ 0 := Finsupp.mem_support_iff.mp hs
  rw [map_smul, pushChainOn_single]
  refine Submodule.smul_mem _ _ (Finsupp.single_mem_supported ℚ _ fun t => ?_)
  rw [th_pushSimplexOn_eq (hcX s hne)]
  exact hfY (hcX s hne t)

theorem boundary_pushChainOn {m : ℕ} {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {X : Set E} {f : E → F} (hf : ContinuousOn f X)
    {c : Chain (m + 1) E} (hcX : ChainIn X c) :
    boundary m (pushChainOn X f hf c) = pushChainOn X f hf (boundary m c) := by
  conv_lhs => rw [th_chain_eq_sum_support c]
  conv_rhs => rw [th_chain_eq_sum_support c]
  simp only [map_sum, map_smul, pushChainOn_single]
  refine Finset.sum_congr rfl fun s hs => ?_
  congr 1
  have hsX : ∀ t, s t ∈ X := hcX s (Finsupp.mem_support_iff.mp hs)
  rw [boundary, Finsupp.linearCombination_single, one_smul, boundary,
    Finsupp.linearCombination_single, one_smul, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pushChainOn_single, th_simplexFace_pushSimplexOn hsX i]

theorem pushChainOn_comp {k : ℕ} {E F G : Type*}
    [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace G]
    {X : Set E} {Y : Set F} {f : E → F} {g : F → G}
    {hf : ContinuousOn f X} {hg : ContinuousOn g Y} (hXY : Set.MapsTo f X Y)
    {c : Chain k E} (hcX : ChainIn X c) :
    pushChainOn Y g hg (pushChainOn X f hf c) = pushChainOn X (g ∘ f) (hg.comp hf hXY) c := by
  conv_lhs => rw [th_chain_eq_sum_support c]
  conv_rhs => rw [th_chain_eq_sum_support c]
  simp only [map_sum, map_smul, pushChainOn_single]
  refine Finset.sum_congr rfl fun s hs => ?_
  congr 2
  have hsX : ∀ t, s t ∈ X := hcX s (Finsupp.mem_support_iff.mp hs)
  have hfsY : ∀ t, pushSimplexOn X f hf s t ∈ Y := fun t => by
    rw [th_pushSimplexOn_eq hsX]
    exact hXY (hsX t)
  ext t
  rw [th_pushSimplexOn_eq hfsY, th_pushSimplexOn_eq hsX, th_pushSimplexOn_eq hsX]
  rfl

theorem pushChainOn_congr_id {k : ℕ} {E : Type*} [TopologicalSpace E]
    {X : Set E} {f : E → E} (hf : ContinuousOn f X) (hid : ∀ x ∈ X, f x = x)
    {c : Chain k E} (hcX : ChainIn X c) :
    pushChainOn X f hf c = c := by
  conv_lhs => rw [th_chain_eq_sum_support c]
  conv_rhs => rw [th_chain_eq_sum_support c]
  rw [map_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [map_smul, pushChainOn_single]
  congr 1
  have hsX : ∀ t, s t ∈ X := hcX s (Finsupp.mem_support_iff.mp hs)
  have heq : pushSimplexOn X f hf s = s := by
    ext t
    rw [th_pushSimplexOn_eq hsX]
    exact hid (s t) (hsX t)
  rw [heq]

/-! ### Topological `T^4` transfer to smooth projective varieties -/

/-- Rational combination `∑_{a<b} q a b • C a b` of arbitrary degree-2 generator chains. -/
noncomputable def torusGenComb {E : Type*} [TopologicalSpace E]
    (C : Fin 4 → Fin 4 → Chain 2 E) (q : Fin 4 → Fin 4 → ℚ) : Chain 2 E :=
  ∑ a : Fin 4, ∑ b : Fin 4, if a < b then q a b • C a b else 0

/-- Given continuous homeomorphic maps `φ : t4_T4 ↔ X : ψ` and smooth 2-chains `C a b` in `X`
continuously homologous in `X` to `pushChainOn t4_T4 φ hφ (t4_torusCycle a b)`, every smooth
2-cycle on `X` is smoothly homologous in `X` to a rational combination of `C a b`. -/
theorem torus_deg2_homologous_of_homeo_gens {n d : ℕ} {X : Set (HSpace n)}
    (hX : SmoothProj n d X) {φ : (Fin 4 → ℂ) → HSpace n} {ψ : HSpace n → (Fin 4 → ℂ)}
    (hφ : ContinuousOn φ t4_T4) (hφX : Set.MapsTo φ t4_T4 X)
    (hψ : ContinuousOn ψ X) (hψX : Set.MapsTo ψ X t4_T4)
    (hφψ : ∀ P ∈ X, φ (ψ P) = P)
    (C : Fin 4 → Fin 4 → Chain 2 (HSpace n))
    (hCS : ∀ a b, a < b → IsSmoothChain (C a b))
    (hCH : ∀ a b, a < b → ∃ H : Chain 3 (HSpace n), ChainIn X H ∧
      boundary 2 H = pushChainOn t4_T4 φ hφ (t4_torusCycle a b) - C a b)
    {c : Chain 2 (HSpace n)} (hcX : ChainIn X c) (hcS : IsSmoothChain c) (hcC : boundary 1 c = 0) :
    ∃ (q : Fin 4 → Fin 4 → ℚ) (B : Chain 3 (HSpace n)),
      ChainIn X B ∧ IsSmoothChain B ∧ boundary 2 B = c - torusGenComb C q := by
  have hψcX : ChainIn t4_T4 (pushChainOn X ψ hψ c) := chainIn_pushChainOn hψX hcX
  have hψcC : boundary 1 (pushChainOn X ψ hψ c) = 0 := by
    rw [boundary_pushChainOn hψ hcX, hcC, map_zero]
  obtain ⟨q, B₀, hB₀X, hB₀bd⟩ := t4_torus_h2_span_continuous hψcX hψcC
  have hback : pushChainOn t4_T4 φ hφ (pushChainOn X ψ hψ c) = c := by
    rw [pushChainOn_comp hψX hcX]
    exact pushChainOn_congr_id (hφ.comp hψ hψX) (fun P hP => hφψ P hP) hcX
  choose H hHX hHbd using fun a : Fin 4 => fun b : Fin 4 => fun hab : a < b => hCH a b hab
  let Hcomb : Chain 3 (HSpace n) :=
    ∑ a : Fin 4, ∑ b : Fin 4, if hab : a < b then q a b • H a b hab else 0
  have hHcombX : ChainIn X Hcomb := by
    refine (chain_mem_supported_iff {s : Simplex 3 (HSpace n) | ∀ t, s t ∈ X} Hcomb).1 ?_
    refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => ?_
    split_ifs with hab
    · exact Submodule.smul_mem _ _
        ((chain_mem_supported_iff {s : Simplex 3 (HSpace n) | ∀ t, s t ∈ X} _).2 (hHX a b hab))
    · exact Submodule.zero_mem _
  have hHcomb_bd : boundary 2 Hcomb =
      (∑ a : Fin 4, ∑ b : Fin 4,
        if a < b then q a b • pushChainOn t4_T4 φ hφ (t4_torusCycle a b) else 0) -
        torusGenComb C q := by
    dsimp only [Hcomb, torusGenComb]
    rw [map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs with hab
    · rw [map_smul, hHbd a b hab, smul_sub]
    · simp
  let Bcont : Chain 3 (HSpace n) := pushChainOn t4_T4 φ hφ B₀ + Hcomb
  have hBcontX : ChainIn X Bcont := th_chainIn_add (chainIn_pushChainOn hφX hB₀X) hHcombX
  have hBcont_bd : boundary 2 Bcont = c - torusGenComb C q := by
    dsimp only [Bcont]
    have hsum : pushChainOn t4_T4 φ hφ
        (∑ a : Fin 4, ∑ b : Fin 4, if a < b then q a b • t4_torusCycle a b else 0) =
        ∑ a : Fin 4, ∑ b : Fin 4,
          if a < b then q a b • pushChainOn t4_T4 φ hφ (t4_torusCycle a b) else 0 := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs <;> simp [map_smul]
    rw [map_add, boundary_pushChainOn hφ hB₀X, hB₀bd, map_sub, hback, hsum, hHcomb_bd]
    abel
  have hbdS : IsSmoothChain (boundary 2 Bcont) := by
    rw [hBcont_bd]
    refine isSmoothChain_sub hcS ?_
    rw [← mem_smoothChains_iff]
    refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => ?_
    split_ifs with hab
    · exact Submodule.smul_mem _ _ ((mem_smoothChains_iff _).2 (hCS a b hab))
    · exact Submodule.zero_mem _
  obtain ⟨B, hBX, hBS, hB⟩ := smoothing_rel_boundary hX Bcont hBcontX hbdS
  exact ⟨q, B, hBX, hBS, by rw [hB, hBcont_bd]⟩

/-- Generator-free topological `T^4` transfer: produces six smooth 2-cycles `C a b` in `X`
(continuously homologous to `φ_# T_ab`) spanning every smooth 2-cycle in `X` modulo smooth
3-boundaries in `X`. -/
theorem torus_deg2_homologous_of_homeo {n d : ℕ} {X : Set (HSpace n)}
    (hX : SmoothProj n d X) {φ : (Fin 4 → ℂ) → HSpace n} {ψ : HSpace n → (Fin 4 → ℂ)}
    (hφ : ContinuousOn φ t4_T4) (hφX : Set.MapsTo φ t4_T4 X)
    (hψ : ContinuousOn ψ X) (hψX : Set.MapsTo ψ X t4_T4)
    (hφψ : ∀ P ∈ X, φ (ψ P) = P) :
    ∃ C : Fin 4 → Fin 4 → Chain 2 (HSpace n),
      (∀ a b, ChainIn X (C a b) ∧ IsSmoothChain (C a b) ∧ boundary 1 (C a b) = 0 ∧
        ∃ H : Chain 3 (HSpace n), ChainIn X H ∧
          boundary 2 H = pushChainOn t4_T4 φ hφ (t4_torusCycle a b) - C a b) ∧
      ∀ {c : Chain 2 (HSpace n)}, ChainIn X c → IsSmoothChain c → boundary 1 c = 0 →
        ∃ (q : Fin 4 → Fin 4 → ℚ) (B : Chain 3 (HSpace n)),
          ChainIn X B ∧ IsSmoothChain B ∧ boundary 2 B = c - torusGenComb C q := by
  have hgen : ∀ a b : Fin 4, ∃ (C0 : Chain 2 (HSpace n)) (H0 : Chain 3 (HSpace n)),
      ChainIn X C0 ∧ IsSmoothChain C0 ∧ boundary 1 C0 = 0 ∧
      ChainIn X H0 ∧ boundary 2 H0 = pushChainOn t4_T4 φ hφ (t4_torusCycle a b) - C0 := by
    intro a b
    have hcX : ChainIn X (pushChainOn t4_T4 φ hφ (t4_torusCycle a b)) :=
      chainIn_pushChainOn hφX (t4_torusCycle_chainIn a b)
    have hcC : boundary 1 (pushChainOn t4_T4 φ hφ (t4_torusCycle a b)) = 0 := by
      rw [boundary_pushChainOn hφ (t4_torusCycle_chainIn a b)]
      have hbd0 : boundary 1 (t4_torusCycle a b) = 0 := t4_torusCycle_isCycle a b
      rw [hbd0, map_zero]
    exact exists_smooth_homologous_cycle hX hcX hcC
  choose C H hCX hCS hCC hHX hHbd using hgen
  refine ⟨C, fun a b => ⟨hCX a b, hCS a b, hCC a b, H a b, hHX a b, hHbd a b⟩, ?_⟩
  intro c hcX hcS hcC
  exact torus_deg2_homologous_of_homeo_gens hX hφ hφX hψ hψX hφψ C
    (fun a b _ => hCS a b) (fun a b _ => ⟨H a b, hHX a b, hHbd a b⟩) hcX hcS hcC

/-- Period identity for forms closed along `X`, using given smooth representatives `C a b`. -/
theorem torus_period_eq_of_homeo_gens {n d : ℕ} {X : Set (HSpace n)}
    (hX : SmoothProj n d X) {φ : (Fin 4 → ℂ) → HSpace n} {ψ : HSpace n → (Fin 4 → ℂ)}
    (hφ : ContinuousOn φ t4_T4) (hφX : Set.MapsTo φ t4_T4 X)
    (hψ : ContinuousOn ψ X) (hψX : Set.MapsTo ψ X t4_T4)
    (hφψ : ∀ P ∈ X, φ (ψ P) = P)
    (C : Fin 4 → Fin 4 → Chain 2 (HSpace n))
    (hCS : ∀ a b, a < b → IsSmoothChain (C a b))
    (hCH : ∀ a b, a < b → ∃ H : Chain 3 (HSpace n), ChainIn X H ∧
      boundary 2 H = pushChainOn t4_T4 φ hφ (t4_torusCycle a b) - C a b)
    {ω : AmbientForm (HSpace n) 2} (hω : ∀ r : ℕ, ContDiff ℝ r ω) (hωX : ClosedAlong X ω)
    {c : Chain 2 (HSpace n)} (hcX : ChainIn X c) (hcS : IsSmoothChain c) (hcC : boundary 1 c = 0) :
    ∃ q : Fin 4 → Fin 4 → ℚ, period ω c =
      ∑ a : Fin 4, ∑ b : Fin 4, if a < b then (q a b : ℂ) * period ω (C a b) else 0 := by
  obtain ⟨q, B, hBX, hBS, hB⟩ :=
    torus_deg2_homologous_of_homeo_gens hX hφ hφX hψ hψX hφψ C hCS hCH hcX hcS hcC
  refine ⟨q, ?_⟩
  rw [period_eq_of_homologous_of_closedAlong hω hωX hBX hBS hB, torusGenComb, pn_period_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [pn_period_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs
  · rw [period_smul]
  · simp [period]

/-- `OffDiagonalTest` period identity for arbitrary smooth 2-cycles on a smooth projective `X`
merely homeomorphic to `t4_T4`, using given smooth representatives `C a b` with `q` independent
of the test form `ω`. -/
theorem torus_offDiagonal_period_eq_of_homeo_gens {n d : ℕ} {X : Set (HSpace n)}
    (hX : SmoothProj n d X) {φ : (Fin 4 → ℂ) → HSpace n} {ψ : HSpace n → (Fin 4 → ℂ)}
    (hφ : ContinuousOn φ t4_T4) (hφX : Set.MapsTo φ t4_T4 X)
    (hψ : ContinuousOn ψ X) (hψX : Set.MapsTo ψ X t4_T4)
    (hφψ : ∀ P ∈ X, φ (ψ P) = P)
    (C : Fin 4 → Fin 4 → Chain 2 (HSpace n))
    (hCS : ∀ a b, a < b → IsSmoothChain (C a b))
    (hCH : ∀ a b, a < b → ∃ H : Chain 3 (HSpace n), ChainIn X H ∧
      boundary 2 H = pushChainOn t4_T4 φ hφ (t4_torusCycle a b) - C a b)
    {c : Chain (2 * 1) (HSpace n)} (hcX : ChainIn X c) (hcS : IsSmoothChain c)
    (hcC : boundary 1 c = 0) :
    ∃ q : Fin 4 → Fin 4 → ℚ, ∀ ω : AmbientForm (HSpace n) (2 * 1), OffDiagonalTest X d 1 ω →
      period ω c = ∑ a : Fin 4, ∑ b : Fin 4,
        if a < b then (q a b : ℂ) * period ω (C a b) else 0 := by
  obtain ⟨q, B, hBX, hBS, hB⟩ :=
    torus_deg2_homologous_of_homeo_gens hX hφ hφX hψ hψX hφψ C hCS hCH hcX hcS hcC
  refine ⟨q, fun ω hω => ?_⟩
  rw [period_eq_of_homologous_of_closedAlong hω.1 (closedAlong_of_offDiagonalTest hX hω) hBX hBS hB,
    torusGenComb, pn_period_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [pn_period_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs
  · rw [period_smul]
  · simp [period]

/-- Generator-free `OffDiagonalTest` period identity for arbitrary smooth 2-cycles on any
smooth projective `X` continuously homeomorphic to `t4_T4`. -/
theorem torus_offDiagonal_period_eq_of_homeo {n d : ℕ} {X : Set (HSpace n)}
    (hX : SmoothProj n d X) {φ : (Fin 4 → ℂ) → HSpace n} {ψ : HSpace n → (Fin 4 → ℂ)}
    (hφ : ContinuousOn φ t4_T4) (hφX : Set.MapsTo φ t4_T4 X)
    (hψ : ContinuousOn ψ X) (hψX : Set.MapsTo ψ X t4_T4)
    (hφψ : ∀ P ∈ X, φ (ψ P) = P) :
    ∃ C : Fin 4 → Fin 4 → Chain (2 * 1) (HSpace n),
      (∀ a b, ChainIn X (C a b) ∧ IsSmoothChain (C a b) ∧ boundary 1 (C a b) = 0 ∧
        ∃ H : Chain 3 (HSpace n), ChainIn X H ∧
          boundary 2 H = pushChainOn t4_T4 φ hφ (t4_torusCycle a b) - C a b) ∧
      ∀ {c : Chain (2 * 1) (HSpace n)}, ChainIn X c → IsSmoothChain c → boundary 1 c = 0 →
        ∃ q : Fin 4 → Fin 4 → ℚ, ∀ ω : AmbientForm (HSpace n) (2 * 1), OffDiagonalTest X d 1 ω →
          period ω c = ∑ a : Fin 4, ∑ b : Fin 4,
            if a < b then (q a b : ℂ) * period ω (C a b) else 0 := by
  obtain ⟨C, hCprop, hCspan⟩ := torus_deg2_homologous_of_homeo hX hφ hφX hψ hψX hφψ
  refine ⟨C, hCprop, fun {c} hcX hcS hcC => ?_⟩
  obtain ⟨q, B, hBX, hBS, hB⟩ := hCspan hcX hcS hcC
  refine ⟨q, fun ω hω => ?_⟩
  rw [period_eq_of_homologous_of_closedAlong hω.1 (closedAlong_of_offDiagonalTest hX hω) hBX hBS hB,
    torusGenComb, pn_period_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [pn_period_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs
  · rw [period_smul]
  · simp [period]

end T4HomeoTransfer


/-! ## Elementary 4-Cylinder Homeomorphism `S^1 × S^1 ↔ E_Gauss`

Constructs an explicit algebraic homeomorphism `gaussE_phi : segreT2 ↔ gaussE : gaussE_psi`
between the real 2-torus `segreT2` and the Gaussian elliptic curve
`gaussE = { [x : y : z] ∈ CP^2 | y^2 z = x^3 - x z^2 }` in `HSpace 2`, without
Weierstrass P or the argument principle.

Method: the Mobius map `w ↦ [ (R*w + 1)*(w - R) : √2*R*Y : (w - R)^2 ]` transforms
`gaussE` to the symmetric quartic `Y^2 = (w^2 - r^2)*(w^2 - R^2)` with real branch points
`±r = ±(√2 - 1)` and `±R = ±(√2 + 1)`, which splits along two symmetric confocal ellipses
into an inner cylinder `C_in`, an outer cylinder `C_out` (smooth across `w = R`), and two
annular sheets `A_+`, `A_-`, glued along the four circles `q = 1, i, -1, -i`. -/

section GaussianEHomeo

/-- The Gaussian elliptic curve `y^2 z = x^3 - x z^2` in `CP^2 ⊆ HSpace 2`. -/
def gaussE : Set (HSpace 2) :=
  { P | ∃ z : Fin 3 → ℂ, z ≠ 0 ∧ projPt z = P ∧ (z 1) ^ 2 * z 2 = (z 0) ^ 3 - z 0 * (z 2) ^ 2 }

lemma ge_vec3_ext {a b : Fin 3 → ℂ} (h0 : a 0 = b 0) (h1 : a 1 = b 1) (h2 : a 2 = b 2) :
    a = b := by
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-! ### 1. Constants and ellipse geometry -/

noncomputable def ge_r : ℝ := Real.sqrt 2 - 1
noncomputable def ge_R : ℝ := Real.sqrt 2 + 1
noncomputable def ge_c0 : ℝ := 3 / (4 * ge_r)
noncomputable def ge_s0 : ℝ := Real.sqrt (ge_c0 ^ 2 - 1)
noncomputable def ge_e0 : ℝ := ge_c0 + ge_s0
noncomputable def ge_ellA : ℝ := ge_r * ge_c0
noncomputable def ge_ellB : ℝ := ge_r * ge_s0

lemma ge_sqrt2_gt_one : (1 : ℝ) < Real.sqrt 2 := by
  rw [← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

lemma ge_sqrt2_lt : Real.sqrt 2 < 3 / 2 := by
  rw [show (3 / 2 : ℝ) = Real.sqrt (9 / 4) by
    rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

lemma ge_r_pos : 0 < ge_r := sub_pos.2 ge_sqrt2_gt_one

lemma ge_R_pos : 0 < ge_R := by unfold ge_R; linarith [ge_sqrt2_gt_one]

lemma ge_r_lt_half : ge_r < 1 / 2 := by unfold ge_r; linarith [ge_sqrt2_lt]

lemma ge_r_mul_R : ge_r * ge_R = 1 := by
  unfold ge_r ge_R
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith

lemma ge_R_sq_add_one : ge_R ^ 2 + 1 = 2 * Real.sqrt 2 * ge_R := by
  unfold ge_R
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith

lemma ge_r_mul_R_c : (ge_r : ℂ) * (ge_R : ℂ) = 1 := by
  exact_mod_cast ge_r_mul_R

lemma ge_R_sq_add_one_c : (ge_R : ℂ) ^ 2 + 1 = 2 * (Real.sqrt 2 : ℂ) * (ge_R : ℂ) := by
  exact_mod_cast ge_R_sq_add_one

lemma ge_R_sub_one_c : (ge_R : ℂ) - 1 = (Real.sqrt 2 : ℂ) := by
  have h : ge_R - 1 = Real.sqrt 2 := by unfold ge_R; ring
  exact_mod_cast h

lemma ge_R_add_one_c : (ge_R : ℂ) + 1 = (Real.sqrt 2 : ℂ) * (ge_R : ℂ) := by
  have h : ge_R + 1 = Real.sqrt 2 * ge_R := by
    unfold ge_R
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  exact_mod_cast h

lemma ge_sqrt2_sq_c : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

lemma ge_c0_gt : 3 / 2 < ge_c0 := by
  unfold ge_c0
  have hr : 4 * ge_r < 2 := by linarith [ge_r_lt_half]
  have hrp : 0 < 4 * ge_r := by linarith [ge_r_pos]
  rw [lt_div_iff₀ hrp]
  nlinarith

lemma ge_c0_gt_one : 1 < ge_c0 := lt_trans (by norm_num) ge_c0_gt

lemma ge_s0_gt_one : 1 < ge_s0 := by
  unfold ge_s0
  have hc : 2 < ge_c0 ^ 2 := by nlinarith [ge_c0_gt]
  rw [Real.lt_sqrt (by norm_num)]
  linarith

lemma ge_s0_pos : 0 < ge_s0 := lt_trans zero_lt_one ge_s0_gt_one

lemma ge_s0_lt_c0 : ge_s0 < ge_c0 := by
  unfold ge_s0
  rw [Real.sqrt_lt' (lt_trans zero_lt_one ge_c0_gt_one)]
  linarith

lemma ge_c0_sq_sub_s0_sq : ge_c0 ^ 2 - ge_s0 ^ 2 = 1 := by
  unfold ge_s0
  have hnn : 0 ≤ ge_c0 ^ 2 - 1 := by nlinarith [ge_c0_gt_one]
  rw [Real.sq_sqrt hnn]
  ring

lemma ge_e0_gt_one : 1 < ge_e0 := by
  unfold ge_e0
  linarith [ge_c0_gt_one, ge_s0_pos]

lemma ge_e0_pos : 0 < ge_e0 := lt_trans zero_lt_one ge_e0_gt_one

lemma ge_e0_inv : ge_e0⁻¹ = ge_c0 - ge_s0 := by
  have hmul : ge_e0 * (ge_c0 - ge_s0) = 1 := by
    unfold ge_e0
    have h := ge_c0_sq_sub_s0_sq
    linarith [show (ge_c0 + ge_s0) * (ge_c0 - ge_s0) = ge_c0 ^ 2 - ge_s0 ^ 2 by ring]
  exact inv_eq_of_mul_eq_one_right hmul

lemma ge_e0_inv_lt_one : ge_e0⁻¹ < 1 := inv_lt_one_of_one_lt₀ ge_e0_gt_one

lemma ge_e0_inv_pos : 0 < ge_e0⁻¹ := inv_pos.2 ge_e0_pos

lemma ge_e0_add_inv : ge_e0 + ge_e0⁻¹ = 2 * ge_c0 := by
  rw [ge_e0_inv]; unfold ge_e0; ring

lemma ge_e0_sub_inv : ge_e0 - ge_e0⁻¹ = 2 * ge_s0 := by
  rw [ge_e0_inv]; unfold ge_e0; ring

lemma ge_ellA_eq : ge_ellA = 3 / 4 := by
  unfold ge_ellA ge_c0
  field_simp [ge_r_pos.ne']

lemma ge_ellB_pos : 0 < ge_ellB := mul_pos ge_r_pos ge_s0_pos

lemma ge_ellB_gt_r : ge_r < ge_ellB := by
  unfold ge_ellB
  nlinarith [ge_r_pos, ge_s0_gt_one]

lemma ge_ellB_lt_ellA : ge_ellB < ge_ellA := by
  unfold ge_ellB ge_ellA
  exact mul_lt_mul_of_pos_left ge_s0_lt_c0 ge_r_pos

lemma ge_ellB_inv_lt_R : ge_ellB⁻¹ < ge_R := by
  have h1 : ge_ellB⁻¹ = ge_R / ge_s0 := by
    unfold ge_ellB
    rw [inv_eq_one_div]
    calc
      (1 : ℝ) / (ge_r * ge_s0) = (ge_r * ge_R) / (ge_r * ge_s0) := by rw [ge_r_mul_R]
      _ = ge_R / ge_s0 := by field_simp [ge_r_pos.ne']
  rw [h1, div_lt_iff₀ ge_s0_pos]
  nlinarith [ge_R_pos, ge_s0_gt_one]

/-! ### 2. Elementary right-half-plane square root -/

noncomputable def ge_rhpSqrt (ζ : ℂ) : ℂ :=
  ⟨Real.sqrt ((‖ζ‖ + ζ.re) / 2), ζ.im / (2 * Real.sqrt ((‖ζ‖ + ζ.re) / 2))⟩

lemma ge_rhpSqrt_arg_pos {ζ : ℂ} (hζ : 0 < ζ.re) : 0 < (‖ζ‖ + ζ.re) / 2 := by
  have hle : 0 ≤ ‖ζ‖ := norm_nonneg ζ
  linarith

lemma ge_rhpSqrt_re_pos {ζ : ℂ} (hζ : 0 < ζ.re) : 0 < (ge_rhpSqrt ζ).re :=
  Real.sqrt_pos.2 (ge_rhpSqrt_arg_pos hζ)

lemma ge_rhpSqrt_sq {ζ : ℂ} (hζ : 0 < ζ.re) : (ge_rhpSqrt ζ) ^ 2 = ζ := by
  set a : ℝ := Real.sqrt ((‖ζ‖ + ζ.re) / 2)
  have ha : 0 < a := Real.sqrt_pos.2 (ge_rhpSqrt_arg_pos hζ)
  have ha2 : a ^ 2 = (‖ζ‖ + ζ.re) / 2 := Real.sq_sqrt (ge_rhpSqrt_arg_pos hζ).le
  have hns : ζ.re ^ 2 + ζ.im ^ 2 = ‖ζ‖ ^ 2 := by
    have h1 := Complex.normSq_eq_norm_sq ζ
    have h2 := Complex.normSq_apply ζ
    linarith [show ζ.re * ζ.re + ζ.im * ζ.im = ζ.re ^ 2 + ζ.im ^ 2 by ring]
  apply Complex.ext
  · simp only [sq, Complex.mul_re, ge_rhpSqrt]
    calc
      a * a - (ζ.im / (2 * a)) * (ζ.im / (2 * a))
          = (4 * (a ^ 2) ^ 2 - ζ.im ^ 2) / (4 * a ^ 2) := by field_simp [ha.ne']; ring
      _ = (4 * ((‖ζ‖ + ζ.re) / 2) ^ 2 - ζ.im ^ 2) / (4 * ((‖ζ‖ + ζ.re) / 2)) := by rw [ha2]
      _ = ζ.re := by
          have hpos : 0 < 4 * ((‖ζ‖ + ζ.re) / 2) := by linarith [ge_rhpSqrt_arg_pos hζ]
          field_simp [hpos.ne']
          linarith
  · simp only [sq, Complex.mul_im, ge_rhpSqrt]
    change a * (ζ.im / (2 * a)) + (ζ.im / (2 * a)) * a = ζ.im
    field_simp [ha.ne']
    ring

lemma ge_rhpSqrt_unique {w ζ : ℂ} (hζ : 0 < ζ.re) (hsq : w ^ 2 = ζ) (hw : 0 < w.re) :
    w = ge_rhpSqrt ζ := by
  have hrt : w ^ 2 = (ge_rhpSqrt ζ) ^ 2 := hsq.trans (ge_rhpSqrt_sq hζ).symm
  have hmul : (w - ge_rhpSqrt ζ) * (w + ge_rhpSqrt ζ) = 0 := by linear_combination hrt
  have hne : w + ge_rhpSqrt ζ ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.zero_re] at hre
    linarith [ge_rhpSqrt_re_pos hζ]
  exact sub_eq_zero.1 ((mul_eq_zero.1 hmul).resolve_right hne)

lemma ge_rhpSqrt_mul_real {c : ℝ} (hc : 0 < c) {ζ : ℂ} (hζ : 0 < ζ.re) :
    ge_rhpSqrt ((c : ℂ) ^ 2 * ζ) = (c : ℂ) * ge_rhpSqrt ζ := by
  have hcre : 0 < ((c : ℂ) ^ 2 * ζ).re := by
    rw [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_pos (sq_pos_of_pos hc) hζ
  symm
  refine ge_rhpSqrt_unique hcre ?_ ?_
  · rw [mul_pow, ge_rhpSqrt_sq hζ]
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_pos hc (ge_rhpSqrt_re_pos hζ)

lemma ge_rhpSqrt_continuousOn : ContinuousOn ge_rhpSqrt {ζ : ℂ | 0 < ζ.re} := by
  have ha : ContinuousOn (fun ζ : ℂ => Real.sqrt ((‖ζ‖ + ζ.re) / 2)) {ζ : ℂ | 0 < ζ.re} :=
    Continuous.continuousOn
      (Real.continuous_sqrt.comp ((continuous_norm.add Complex.continuous_re).div_const 2))
  have him : ContinuousOn (fun ζ : ℂ => ζ.im / (2 * Real.sqrt ((‖ζ‖ + ζ.re) / 2)))
      {ζ : ℂ | 0 < ζ.re} := by
    refine Complex.continuous_im.continuousOn.div (continuousOn_const.mul ha) fun ζ hζ => ?_
    exact mul_ne_zero (by norm_num) (ge_rhpSqrt_re_pos hζ).ne'
  have h_add : ContinuousOn (fun ζ : ℂ => (Real.sqrt ((‖ζ‖ + ζ.re) / 2) : ℂ) +
      ((ζ.im / (2 * Real.sqrt ((‖ζ‖ + ζ.re) / 2)) : ℝ) : ℂ) * Complex.I) {ζ : ℂ | 0 < ζ.re} :=
    (Complex.continuous_ofReal.continuousOn.comp ha (Set.mapsTo_univ _ _)).add
      ((Complex.continuous_ofReal.continuousOn.comp him (Set.mapsTo_univ _ _)).mul
        continuousOn_const)
  refine h_add.congr fun ζ _ => ?_
  dsimp only [ge_rhpSqrt]
  apply Complex.ext
  · rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  · rw [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring

/-! ### 3. Circle, ellipse, and quartic helpers -/

lemma ge_star_eq_inv {u : ℂ} (hu : ‖u‖ = 1) : star u = u⁻¹ := by
  have h1 : (Complex.normSq u : ℂ) = u * star u := by rw [Complex.star_def, Complex.mul_conj]
  have h2 : Complex.normSq u = 1 := by rw [Complex.normSq_eq_norm_sq, hu, one_pow]
  have hmul : star u * u = 1 := by rw [mul_comm, ← h1, h2, Complex.ofReal_one]
  exact (inv_eq_of_mul_eq_one_left hmul).symm

lemma ge_star_re {u : ℂ} : (star u).re = u.re := Complex.conj_re u
lemma ge_star_im {u : ℂ} : (star u).im = -u.im := Complex.conj_im u

lemma ge_re_pos_of_norm_lt_one {ζ : ℂ} (h : ‖ζ‖ < 1) : 0 < (1 - ζ).re := by
  have hle : ζ.re ≤ ‖ζ‖ := Complex.re_le_norm ζ
  simp only [Complex.sub_re, Complex.one_re]
  linarith

lemma ge_re_pos_R_sq_sub {w : ℂ} (hw : ‖w‖ < ge_R) : 0 < ((ge_R : ℂ) ^ 2 - w ^ 2).re := by
  have hnw : ‖w ^ 2‖ < ge_R ^ 2 := by
    rw [norm_pow]
    nlinarith [norm_nonneg w]
  have hre : (w ^ 2).re ≤ ‖w ^ 2‖ := Complex.re_le_norm _
  simp only [Complex.sub_re]
  have hR : ((ge_R : ℂ) ^ 2).re = ge_R ^ 2 := by
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  linarith

noncomputable def ge_Q (w : ℂ) : ℝ :=
  (w.re / ge_ellA) ^ 2 + (w.im / ge_ellB) ^ 2

noncomputable def ge_zbnd (u : ℂ) : ℂ :=
  (ge_r / 2 : ℂ) * ((ge_e0 : ℂ) * u + (ge_e0⁻¹ : ℂ) * star u)

lemma ge_Q_star (w : ℂ) : ge_Q (star w) = ge_Q w := by
  simp [ge_Q, neg_div]

lemma ge_Q_smul (c : ℝ) (w : ℂ) : ge_Q ((c : ℂ) * w) = c ^ 2 * ge_Q w := by
  simp only [ge_Q, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero, mul_div_assoc, mul_pow]
  ring

lemma ge_w_re_im {ρ : ℝ} {u : ℂ} :
    let w : ℂ := (ge_r / 2 : ℂ) * ((ρ : ℂ) * u + ((ρ⁻¹ : ℝ) : ℂ) * star u)
    w.re = (ge_r / 2) * (ρ + ρ⁻¹) * u.re ∧ w.im = (ge_r / 2) * (ρ - ρ⁻¹) * u.im := by
  intro w
  dsimp only [w]
  constructor
  · simp only [Complex.mul_re, Complex.add_re, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.ofReal_re, Complex.ofReal_im, ge_star_re, zero_mul, sub_zero]
    ring
  · simp only [Complex.mul_im, Complex.add_im, Complex.div_ofNat_re,
      Complex.div_ofNat_im, Complex.ofReal_re, Complex.ofReal_im, ge_star_im, zero_mul, add_zero]
    ring

lemma ge_Q_ellipse_formula {ρ : ℝ} (hρ : 0 < ρ) {u : ℂ} (hu : ‖u‖ = 1) :
    let w : ℂ := (ge_r / 2 : ℂ) * ((ρ : ℂ) * u + ((ρ⁻¹ : ℝ) : ℂ) * star u)
    ge_Q w - 1 =
      ((ρ + ρ⁻¹) ^ 2 - 4 * ge_c0 ^ 2) * ((u.re / (2 * ge_c0)) ^ 2 + (u.im / (2 * ge_s0)) ^ 2) := by
  intro w
  obtain ⟨hre, him⟩ := ge_w_re_im (ρ := ρ) (u := u)
  change w.re = _ at hre
  change w.im = _ at him
  have hu2 : u.re ^ 2 + u.im ^ 2 = 1 := by
    have h1 := Complex.normSq_eq_norm_sq u
    have h2 := Complex.normSq_apply u
    rw [hu] at h1
    nlinarith
  have hc0 : ge_c0 ≠ 0 := by linarith [ge_c0_gt_one]
  have hs0 : ge_s0 ≠ 0 := ge_s0_pos.ne'
  have hA : w.re / ge_ellA = ((ρ + ρ⁻¹) / (2 * ge_c0)) * u.re := by
    rw [hre, show ge_ellA = ge_r * ge_c0 from rfl]
    field_simp [ge_r_pos.ne', hc0]
  have hB : w.im / ge_ellB = ((ρ - ρ⁻¹) / (2 * ge_s0)) * u.im := by
    rw [him, show ge_ellB = ge_r * ge_s0 from rfl]
    field_simp [ge_r_pos.ne', hs0]
  have hD : (ρ + ρ⁻¹) ^ 2 - 4 * ge_c0 ^ 2 = (ρ - ρ⁻¹) ^ 2 - 4 * ge_s0 ^ 2 := by
    have hc := ge_c0_sq_sub_s0_sq
    field_simp [hρ.ne']
    linear_combination 4 * ρ ^ 2 * (-hc)
  unfold ge_Q
  rw [hA, hB]
  have h1 : (((ρ + ρ⁻¹) / (2 * ge_c0)) * u.re) ^ 2 + (((ρ - ρ⁻¹) / (2 * ge_s0)) * u.im) ^ 2 - 1 =
      (((ρ + ρ⁻¹) ^ 2 - 4 * ge_c0 ^ 2) / (4 * ge_c0 ^ 2)) * u.re ^ 2 +
        (((ρ - ρ⁻¹) ^ 2 - 4 * ge_s0 ^ 2) / (4 * ge_s0 ^ 2)) * u.im ^ 2 := by
    calc
      (((ρ + ρ⁻¹) / (2 * ge_c0)) * u.re) ^ 2 + (((ρ - ρ⁻¹) / (2 * ge_s0)) * u.im) ^ 2 - 1
          = (((ρ + ρ⁻¹) / (2 * ge_c0)) * u.re) ^ 2 + (((ρ - ρ⁻¹) / (2 * ge_s0)) * u.im) ^ 2 -
              (u.re ^ 2 + u.im ^ 2) := by rw [hu2]
      _ = (((ρ + ρ⁻¹) ^ 2 - 4 * ge_c0 ^ 2) / (4 * ge_c0 ^ 2)) * u.re ^ 2 +
            (((ρ - ρ⁻¹) ^ 2 - 4 * ge_s0 ^ 2) / (4 * ge_s0 ^ 2)) * u.im ^ 2 := by
            field_simp [hc0, hs0]
            ring
  rw [h1, ← hD]
  ring

lemma ge_Q_ellipse_iff {ρ : ℝ} (hρ : 0 < ρ) {u : ℂ} (hu : ‖u‖ = 1) :
    ge_Q ((ge_r / 2 : ℂ) * ((ρ : ℂ) * u + ((ρ⁻¹ : ℝ) : ℂ) * star u)) ≤ 1 ↔
      ge_e0⁻¹ ≤ ρ ∧ ρ ≤ ge_e0 := by
  have hu2 : u.re ^ 2 + u.im ^ 2 = 1 := by
    have h1 := Complex.normSq_eq_norm_sq u
    have h2 := Complex.normSq_apply u
    rw [hu] at h1
    nlinarith
  have hpos : 0 < (u.re / (2 * ge_c0)) ^ 2 + (u.im / (2 * ge_s0)) ^ 2 := by
    have h1 : 0 ≤ (u.re / (2 * ge_c0)) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (u.im / (2 * ge_s0)) ^ 2 := sq_nonneg _
    rcases eq_or_ne u.re 0 with hr0 | hr0
    · have hi : u.im ^ 2 = 1 := by rw [hr0, sq, zero_mul, zero_add] at hu2; exact hu2
      have hdiv : 0 < (u.im / (2 * ge_s0)) ^ 2 := by
        rw [div_pow, hi]
        exact div_pos one_pos (sq_pos_of_pos (mul_pos (by norm_num) ge_s0_pos))
      exact add_pos_of_nonneg_of_pos h1 hdiv
    · have hdiv : 0 < (u.re / (2 * ge_c0)) ^ 2 := by
        rw [div_pow]
        exact div_pos (sq_pos_of_ne_zero hr0)
          (sq_pos_of_pos (mul_pos (by norm_num) (lt_trans zero_lt_one ge_c0_gt_one)))
      exact add_pos_of_pos_of_nonneg hdiv h2
  have hfac : ρ ^ 2 * ((ρ + ρ⁻¹) ^ 2 - 4 * ge_c0 ^ 2) =
      (ρ - ge_e0) * (ρ - ge_e0⁻¹) * (ρ ^ 2 + 2 * ge_c0 * ρ + 1) := by
    have hsum : ge_e0 + ge_e0⁻¹ = 2 * ge_c0 := ge_e0_add_inv
    have hmul : ge_e0 * ge_e0⁻¹ = 1 := mul_inv_cancel₀ ge_e0_pos.ne'
    have h1 : ρ ^ 2 * ((ρ + ρ⁻¹) ^ 2 - 4 * ge_c0 ^ 2) = (ρ ^ 2 + 1) ^ 2 - 4 * ge_c0 ^ 2 * ρ ^ 2 := by
      field_simp [hρ.ne']
    rw [h1]
    calc
      (ρ ^ 2 + 1) ^ 2 - 4 * ge_c0 ^ 2 * ρ ^ 2
          = (ρ ^ 2 - 2 * ge_c0 * ρ + 1) * (ρ ^ 2 + 2 * ge_c0 * ρ + 1) := by ring
      _ = (ρ ^ 2 - (ge_e0 + ge_e0⁻¹) * ρ + ge_e0 * ge_e0⁻¹) * (ρ ^ 2 + 2 * ge_c0 * ρ + 1) := by
            rw [hsum, hmul]
      _ = (ρ - ge_e0) * (ρ - ge_e0⁻¹) * (ρ ^ 2 + 2 * ge_c0 * ρ + 1) := by ring
  have hquad : 0 < ρ ^ 2 + 2 * ge_c0 * ρ + 1 := by nlinarith [ge_c0_gt_one]
  rw [← sub_nonpos, ge_Q_ellipse_formula hρ hu]
  constructor
  · intro hle
    have hD : (ρ + ρ⁻¹) ^ 2 - 4 * ge_c0 ^ 2 ≤ 0 := nonpos_of_mul_nonpos_left hle hpos
    have hprod : (ρ - ge_e0) * (ρ - ge_e0⁻¹) * (ρ ^ 2 + 2 * ge_c0 * ρ + 1) ≤ 0 := by
      rw [← hfac]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ρ) hD
    have hlin : (ρ - ge_e0) * (ρ - ge_e0⁻¹) ≤ 0 := nonpos_of_mul_nonpos_left hprod hquad
    rcases lt_or_ge ρ ge_e0⁻¹ with hlt | hge
    · have : 0 < (ρ - ge_e0) * (ρ - ge_e0⁻¹) :=
        mul_pos_of_neg_of_neg (by linarith [ge_e0_inv_lt_one, ge_e0_gt_one]) (by linarith)
      linarith
    · refine ⟨hge, ?_⟩
      by_contra hgt
      push Not at hgt
      have : 0 < (ρ - ge_e0) * (ρ - ge_e0⁻¹) :=
        mul_pos (by linarith) (by linarith [ge_e0_inv_lt_one, ge_e0_gt_one])
      linarith
  · rintro ⟨h1, h2⟩
    have hlin : (ρ - ge_e0) * (ρ - ge_e0⁻¹) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    have hD : (ρ + ρ⁻¹) ^ 2 - 4 * ge_c0 ^ 2 ≤ 0 := by
      have hprod : ρ ^ 2 * ((ρ + ρ⁻¹) ^ 2 - 4 * ge_c0 ^ 2) ≤ 0 := by
        rw [hfac]
        exact mul_nonpos_of_nonpos_of_nonneg hlin hquad.le
      exact nonpos_of_mul_nonpos_right hprod (sq_pos_of_pos hρ)
    exact mul_nonpos_of_nonpos_of_nonneg hD hpos.le

lemma ge_Q_zbnd {u : ℂ} (hu : ‖u‖ = 1) : ge_Q (ge_zbnd u) = 1 := by
  have h := ge_Q_ellipse_formula ge_e0_pos hu
  have hzb : ge_zbnd u = (ge_r / 2 : ℂ) * ((ge_e0 : ℂ) * u + ((ge_e0⁻¹ : ℝ) : ℂ) * star u) := by
    simp [ge_zbnd, Complex.ofReal_inv]
  have he_real : (ge_e0 + ge_e0⁻¹) ^ 2 - 4 * ge_c0 ^ 2 = 0 := by rw [ge_e0_add_inv]; ring
  rw [hzb]
  dsimp only at h
  rw [he_real, zero_mul, sub_eq_zero] at h
  exact h

lemma ge_zbnd_re_im (u : ℂ) :
    (ge_zbnd u).re = ge_r * ge_c0 * u.re ∧ (ge_zbnd u).im = ge_r * ge_s0 * u.im := by
  have h := ge_w_re_im (ρ := ge_e0) (u := u)
  have hzb : ge_zbnd u = (ge_r / 2 : ℂ) * ((ge_e0 : ℂ) * u + ((ge_e0⁻¹ : ℝ) : ℂ) * star u) := by
    simp [ge_zbnd, Complex.ofReal_inv]
  rw [hzb]
  dsimp only at h
  constructor
  · rw [h.1, ge_e0_add_inv]; ring
  · rw [h.2, ge_e0_sub_inv]; ring

lemma ge_zbnd_star (u : ℂ) : ge_zbnd (star u) = star (ge_zbnd u) := by
  have h1 := ge_zbnd_re_im (star u)
  have h2 := ge_zbnd_re_im u
  apply Complex.ext
  · rw [h1.1, ge_star_re, ge_star_re, h2.1]
  · rw [h1.2, ge_star_im, ge_star_im, h2.2]; ring

lemma ge_norm_le_of_Q_le_one {w : ℂ} (hw : ge_Q w ≤ 1) : ‖w‖ ≤ 3 / 4 := by
  have hw2 : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    have h1 := Complex.normSq_eq_norm_sq w
    have h2 := Complex.normSq_apply w
    linarith [show w.re * w.re + w.im * w.im = w.re ^ 2 + w.im ^ 2 by ring]
  have hle : w.re ^ 2 + w.im ^ 2 ≤ (3 / 4 : ℝ) ^ 2 * ge_Q w := by
    have hAB : ge_ellB ≤ 3 / 4 := ge_ellA_eq ▸ ge_ellB_lt_ellA.le
    have hBpos : 0 < ge_ellB := ge_ellB_pos
    have hAeq : ge_ellA = 3 / 4 := ge_ellA_eq
    unfold ge_Q
    rw [hAeq]
    have hre : w.re ^ 2 = (3 / 4) ^ 2 * (w.re / (3 / 4)) ^ 2 := by ring
    have him : w.im ^ 2 ≤ (3 / 4) ^ 2 * (w.im / ge_ellB) ^ 2 := by
      have : w.im ^ 2 = ge_ellB ^ 2 * (w.im / ge_ellB) ^ 2 := by field_simp [hBpos.ne']
      rw [this]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hBpos.le hAB 2) (sq_nonneg _)
    linarith
  have hsq : ‖w‖ ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by rw [hw2]; nlinarith
  nlinarith [norm_nonneg w]

lemma ge_norm_bounds_of_Q_eq_one {z0 : ℂ} (hz0 : ge_Q z0 = 1) :
    ge_ellB ≤ ‖z0‖ ∧ ‖z0‖ ≤ 3 / 4 := by
  refine ⟨?_, ge_norm_le_of_Q_le_one hz0.le⟩
  have hw2 : ‖z0‖ ^ 2 = z0.re ^ 2 + z0.im ^ 2 := by
    have h1 := Complex.normSq_eq_norm_sq z0
    have h2 := Complex.normSq_apply z0
    linarith [show z0.re * z0.re + z0.im * z0.im = z0.re ^ 2 + z0.im ^ 2 by ring]
  have hle : ge_ellB ^ 2 * ge_Q z0 ≤ z0.re ^ 2 + z0.im ^ 2 := by
    have hAB : ge_ellB ≤ ge_ellA := ge_ellB_lt_ellA.le
    have hBpos : 0 < ge_ellB := ge_ellB_pos
    have hApos : 0 < ge_ellA := by rw [ge_ellA_eq]; norm_num
    unfold ge_Q
    have him : ge_ellB ^ 2 * (z0.im / ge_ellB) ^ 2 = z0.im ^ 2 := by field_simp [hBpos.ne']
    have hre : ge_ellB ^ 2 * (z0.re / ge_ellA) ^ 2 ≤ z0.re ^ 2 := by
      have hr : z0.re ^ 2 = ge_ellA ^ 2 * (z0.re / ge_ellA) ^ 2 := by field_simp [hApos.ne']
      rw [hr]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hBpos.le hAB 2) (sq_nonneg _)
    linarith
  rw [hz0, mul_one, ← hw2] at hle
  nlinarith [norm_nonneg z0, ge_ellB_pos]

lemma ge_zbnd_ne_zero {u : ℂ} (hu : ‖u‖ = 1) : ge_zbnd u ≠ 0 := by
  intro h0
  have hq := ge_Q_zbnd hu
  rw [h0] at hq
  simp [ge_Q] at hq

lemma ge_uv_div_w_re_pos {e : ℝ} (he : 1 < e) {u : ℂ} (hu : ‖u‖ = 1) :
    let w : ℂ := (ge_r / 2 : ℂ) * ((e : ℂ) * u + ((e⁻¹ : ℝ) : ℂ) * star u)
    let uv : ℂ := (ge_r / 2 : ℂ) * ((e : ℂ) * u - ((e⁻¹ : ℝ) : ℂ) * star u)
    w ≠ 0 ∧ 0 < (uv / w).re ∧ (uv / w) ^ 2 = 1 - (ge_r : ℂ) ^ 2 / w ^ 2 := by
  intro w uv
  have hepos : 0 < e := lt_trans zero_lt_one he
  have h1 : (ge_r / 2 : ℂ) ≠ 0 := by
    have : (ge_r / 2 : ℝ) ≠ 0 := by linarith [ge_r_pos]
    exact_mod_cast this
  have hstar : star u = u⁻¹ := ge_star_eq_inv hu
  have hne : (e : ℂ) * u + ((e⁻¹ : ℝ) : ℂ) * star u ≠ 0 := by
    intro h0
    have heq : (e : ℂ) * u = -(((e⁻¹ : ℝ) : ℂ) * star u) := eq_neg_of_add_eq_zero_left h0
    have hn := congrArg norm heq
    simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hepos,
      abs_of_pos (inv_pos.2 hepos), hu, mul_one, norm_star] at hn
    have hmul : e * e = 1 := by
      calc
        e * e = e * e⁻¹ := by rw [← hn]
        _ = 1 := mul_inv_cancel₀ hepos.ne'
    nlinarith
  have hwne : w ≠ 0 := mul_ne_zero h1 hne
  refine ⟨hwne, ?_, ?_⟩
  · set A : ℂ := (e : ℂ) * u + ((e⁻¹ : ℝ) : ℂ) * star u
    set B : ℂ := (e : ℂ) * u - ((e⁻¹ : ℝ) : ℂ) * star u
    have hdiv : uv / w = B / A := by
      dsimp only [uv, w, A, B]
      rw [mul_div_mul_left _ _ h1]
    have hre : (B / A).re = (B * star A).re / Complex.normSq A := by
      rw [Complex.div_re, Complex.normSq_apply, Complex.mul_re, ge_star_re, ge_star_im]
      ring
    have hu_sq : u * star u = 1 := by rw [hstar, mul_inv_cancel₀ (by intro h; simp [h] at hu)]
    have hBstarA : (B * star A).re = e ^ 2 - e⁻¹ ^ 2 := by
      have hid : B * star A =
          (((e ^ 2 - e⁻¹ ^ 2 : ℝ) : ℂ) * (u * star u)) +
            (((e : ℂ) * ((e⁻¹ : ℝ) : ℂ)) * (u ^ 2 - (star u) ^ 2)) := by
        dsimp only [A, B]
        simp only [star_add, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj,
          Complex.ofReal_sub, Complex.ofReal_pow]
        ring
      rw [hid, hu_sq, mul_one, Complex.add_re, Complex.ofReal_re]
      have hmid : (((e : ℂ) * ((e⁻¹ : ℝ) : ℂ)) * (u ^ 2 - (star u) ^ 2)).re = 0 := by
        have hee : (e : ℂ) * ((e⁻¹ : ℝ) : ℂ) = 1 := by exact_mod_cast mul_inv_cancel₀ hepos.ne'
        rw [hee, one_mul, Complex.sub_re]
        have hs : ((star u) ^ 2).re = (u ^ 2).re := by
          simp only [sq, Complex.mul_re, ge_star_re, ge_star_im]
          ring
        linarith
      linarith
    rw [hdiv, hre, hBstarA]
    refine div_pos ?_ (Complex.normSq_pos.2 hne)
    have hlt : e⁻¹ < e := lt_trans (inv_lt_one_of_one_lt₀ he) he
    nlinarith [inv_pos.2 hepos]
  · have hu_ne : u ≠ 0 := by intro h; simp [h] at hu
    have hid : w ^ 2 - uv ^ 2 = (ge_r : ℂ) ^ 2 := by
      dsimp only [w, uv]
      rw [hstar]
      have hsq : (u * u⁻¹) = 1 := mul_inv_cancel₀ hu_ne
      calc
        ((ge_r : ℂ) / 2 * ((e : ℂ) * u + ((e⁻¹ : ℝ) : ℂ) * u⁻¹)) ^ 2 -
            ((ge_r : ℂ) / 2 * ((e : ℂ) * u - ((e⁻¹ : ℝ) : ℂ) * u⁻¹)) ^ 2
            = (ge_r : ℂ) ^ 2 * ((e : ℂ) * ((e⁻¹ : ℝ) : ℂ)) * (u * u⁻¹) := by ring
        _ = (ge_r : ℂ) ^ 2 := by
            have hee : (e : ℂ) * ((e⁻¹ : ℝ) : ℂ) = 1 := by
              exact_mod_cast mul_inv_cancel₀ hepos.ne'
            rw [hee, hsq, mul_one, mul_one]
    field_simp [hwne]
    linear_combination -hid

/-! ### 4. Homogeneous quartic-to-cubic maps -/

noncomputable def ge_quarticToProj (w Y : ℂ) : HSpace 2 :=
  projPt ![((ge_R : ℂ) * w + 1) * (w - (ge_R : ℂ)), (Real.sqrt 2 : ℂ) * (ge_R : ℂ) * Y,
    (w - (ge_R : ℂ)) ^ 2]

noncomputable def ge_outToProj (z' : ℂ) : HSpace 2 :=
  let w' : ℂ := (ge_r / 2 : ℂ) * (z' + z'⁻¹)
  projPt ![-2 * ((ge_R : ℂ) + w') * z' * (z' - 1),
    2 * (Real.sqrt 2 : ℂ) * Complex.I * z' * (z' + 1) * ge_rhpSqrt ((ge_R : ℂ) ^ 2 - w' ^ 2),
    (z' - 1) ^ 3]

lemma ge_quarticToProj_mem {w Y : ℂ} (hw : w ≠ (ge_R : ℂ))
    (hY : Y ^ 2 = (w ^ 2 - (ge_r : ℂ) ^ 2) * (w ^ 2 - (ge_R : ℂ) ^ 2)) :
    ge_quarticToProj w Y ∈ gaussE := by
  let v : Fin 3 → ℂ :=
    ![((ge_R : ℂ) * w + 1) * (w - (ge_R : ℂ)), (Real.sqrt 2 : ℂ) * (ge_R : ℂ) * Y,
      (w - (ge_R : ℂ)) ^ 2]
  refine ⟨v, ?_, rfl, ?_⟩
  · intro hv0
    exact pow_ne_zero 2 (sub_ne_zero.2 hw) (congrFun hv0 2)
  · simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    set s : ℂ := (Real.sqrt 2 : ℂ)
    set R : ℂ := (ge_R : ℂ)
    set r : ℂ := (ge_r : ℂ)
    have hrR : r * R = 1 := ge_r_mul_R_c
    have hRsub : R - 1 = s := ge_R_sub_one_c
    have hRadd : R + 1 = s * R := ge_R_add_one_c
    have hs2 : s ^ 2 = 2 := ge_sqrt2_sq_c
    have hf1 : (R * w + 1) - (w - R) = s * (w + R) := by
      linear_combination w * hRsub + hRadd
    have hf2 : (R * w + 1) + (w - R) = s * R * (w - r) := by
      linear_combination w * hRadd - hRsub + s * hrR
    have hdiff : (R * w + 1) ^ 2 - (w - R) ^ 2 = 2 * R * (w + R) * (w - r) := by
      calc
        (R * w + 1) ^ 2 - (w - R) ^ 2
            = ((R * w + 1) - (w - R)) * ((R * w + 1) + (w - R)) := by ring
        _ = (s * (w + R)) * (s * R * (w - r)) := by rw [hf1, hf2]
        _ = s ^ 2 * R * (w + R) * (w - r) := by ring
        _ = 2 * R * (w + R) * (w - r) := by rw [hs2]
    have hRw : R * w + 1 = R * (w + r) := by linear_combination -hrR
    calc
      (s * R * Y) ^ 2 * (w - R) ^ 2
          = s ^ 2 * R ^ 2 * Y ^ 2 * (w - R) ^ 2 := by ring
      _ = 2 * R ^ 2 * ((w ^ 2 - r ^ 2) * (w ^ 2 - R ^ 2)) * (w - R) ^ 2 := by rw [hs2, hY]
      _ = (R * (w + r)) * (w - R) ^ 3 * (2 * R * (w + R) * (w - r)) := by ring
      _ = ((R * w + 1) * (w - R)) * ((R * w + 1) ^ 2 - (w - R) ^ 2) * (w - R) ^ 2 := by
            rw [← hRw, ← hdiff]
            ring
      _ = ((R * w + 1) * (w - R)) ^ 3 - ((R * w + 1) * (w - R)) * ((w - R) ^ 2) ^ 2 := by ring

lemma ge_outToProj_mem {z' : ℂ} (hz' : z' ≠ 0)
    (hre : 0 < ((ge_R : ℂ) ^ 2 - ((ge_r / 2 : ℂ) * (z' + z'⁻¹)) ^ 2).re) :
    ge_outToProj z' ∈ gaussE := by
  set w' : ℂ := (ge_r / 2 : ℂ) * (z' + z'⁻¹)
  set S : ℂ := ge_rhpSqrt ((ge_R : ℂ) ^ 2 - w' ^ 2)
  set s : ℂ := (Real.sqrt 2 : ℂ)
  set R : ℂ := (ge_R : ℂ)
  set r : ℂ := (ge_r : ℂ)
  let v : Fin 3 → ℂ :=
    ![-2 * (R + w') * z' * (z' - 1), 2 * s * Complex.I * z' * (z' + 1) * S, (z' - 1) ^ 3]
  have hS : S ≠ 0 := by
    intro hs0
    have hre0 := congrArg Complex.re hs0
    rw [Complex.zero_re] at hre0
    linarith [ge_rhpSqrt_re_pos hre]
  refine ⟨v, ?_, rfl, ?_⟩
  · intro hv0
    by_cases hz1 : z' = 1
    · have h1 : v 1 = 0 := congrFun hv0 1
      simp only [v, Matrix.cons_val_one, hz1] at h1
      have hsne : s ≠ 0 :=
        Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
      have hprod : 2 * s * Complex.I * 1 * (1 + 1) * S = 0 := h1
      simp only [mul_one, mul_eq_zero, OfNat.ofNat_ne_zero, hsne, Complex.I_ne_zero, hS,
        or_self, false_or] at hprod
      norm_num at hprod
    · exact pow_ne_zero 3 (sub_ne_zero.2 hz1) (congrFun hv0 2)
  · simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hrR : r * R = 1 := ge_r_mul_R_c
    have hRsub : R - 1 = s := ge_R_sub_one_c
    have hRadd : R + 1 = s * R := ge_R_add_one_c
    have hs2 : s ^ 2 = 2 := ge_sqrt2_sq_c
    have hS2 : S ^ 2 = R ^ 2 - w' ^ 2 := by
      dsimp only [S]
      exact ge_rhpSqrt_sq hre
    have hwz : 2 * z' * w' = r * (z' ^ 2 + 1) := by
      dsimp only [w', r]
      field_simp [hz']
    have hz_minus : (z' - 1) ^ 2 = -2 * z' * (1 - R * w') := by
      calc
        (z' - 1) ^ 2 = z' ^ 2 + 1 - 2 * z' := by ring
        _ = r * R * (z' ^ 2 + 1) - 2 * z' := by rw [hrR, one_mul]
        _ = R * (2 * z' * w') - 2 * z' := by rw [hwz]; ring
        _ = -2 * z' * (1 - R * w') := by ring
    have hz_plus : (z' + 1) ^ 2 = 2 * z' * (1 + R * w') := by
      calc
        (z' + 1) ^ 2 = z' ^ 2 + 1 + 2 * z' := by ring
        _ = r * R * (z' ^ 2 + 1) + 2 * z' := by rw [hrR, one_mul]
        _ = R * (2 * z' * w') + 2 * z' := by rw [hwz]; ring
        _ = 2 * z' * (1 + R * w') := by ring
    have hdiff : (R + w') ^ 2 - (1 - R * w') ^ 2 = 2 * (1 + R * w') * (R - w') := by
      have hf1 : (R + w') - (1 - R * w') = s * (1 + R * w') := by
        linear_combination hRsub + w' * hRadd
      have hf2 : (R + w') + (1 - R * w') = s * (R - w') := by
        linear_combination hRadd - w' * hRsub
      calc
        (R + w') ^ 2 - (1 - R * w') ^ 2
            = ((R + w') - (1 - R * w')) * ((R + w') + (1 - R * w')) := by ring
        _ = (s * (1 + R * w')) * (s * (R - w')) := by rw [hf1, hf2]
        _ = s ^ 2 * (1 + R * w') * (R - w') := by ring
        _ = 2 * (1 + R * w') * (R - w') := by rw [hs2]
    have hsq_factor : (-2 * (R + w') * z' * (z' - 1)) ^ 2 - ((z' - 1) ^ 3) ^ 2 =
        8 * z' ^ 2 * (z' - 1) ^ 2 * (1 + R * w') * (R - w') := by
      calc
        (-2 * (R + w') * z' * (z' - 1)) ^ 2 - ((z' - 1) ^ 3) ^ 2
            = (z' - 1) ^ 2 * (4 * (R + w') ^ 2 * z' ^ 2 - ((z' - 1) ^ 2) ^ 2) := by ring
        _ = (z' - 1) ^ 2 * (4 * (R + w') ^ 2 * z' ^ 2 - (-2 * z' * (1 - R * w')) ^ 2) := by
              rw [hz_minus]
        _ = 4 * z' ^ 2 * (z' - 1) ^ 2 * ((R + w') ^ 2 - (1 - R * w') ^ 2) := by ring
        _ = 4 * z' ^ 2 * (z' - 1) ^ 2 * (2 * (1 + R * w') * (R - w')) := by rw [hdiff]
        _ = 8 * z' ^ 2 * (z' - 1) ^ 2 * (1 + R * w') * (R - w') := by ring
    calc
      (2 * s * Complex.I * z' * (z' + 1) * S) ^ 2 * (z' - 1) ^ 3
          = 4 * s ^ 2 * (-1) * z' ^ 2 * (z' + 1) ^ 2 * S ^ 2 * (z' - 1) ^ 3 := by
              rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, Complex.I_sq]
              ring
      _ = -8 * z' ^ 2 * (2 * z' * (1 + R * w')) * (R ^ 2 - w' ^ 2) * (z' - 1) ^ 3 := by
            rw [hs2, hz_plus, hS2]
            ring
      _ = (-2 * (R + w') * z' * (z' - 1)) *
            (8 * z' ^ 2 * (z' - 1) ^ 2 * (1 + R * w') * (R - w')) := by ring
      _ = (-2 * (R + w') * z' * (z' - 1)) *
            ((-2 * (R + w') * z' * (z' - 1)) ^ 2 - ((z' - 1) ^ 3) ^ 2) := by
            rw [← hsq_factor]
      _ = (-2 * (R + w') * z' * (z' - 1)) ^ 3 -
            (-2 * (R + w') * z' * (z' - 1)) * ((z' - 1) ^ 3) ^ 2 := by ring

lemma ge_outToProj_eq_inv {z' : ℂ} (hz' : z' ≠ 0) (hz1 : z' ≠ 1) :
    let w' : ℂ := (ge_r / 2 : ℂ) * (z' + z'⁻¹)
    let Y' : ℂ := (ge_r / 2 : ℂ) * (z' - z'⁻¹) * (Complex.I * ge_rhpSqrt ((ge_R : ℂ) ^ 2 - w' ^ 2))
    ge_outToProj z' =
      projPt ![((ge_R : ℂ) + w') * (1 - (ge_R : ℂ) * w'),
        (Real.sqrt 2 : ℂ) * (ge_R : ℂ) * Y', (1 - (ge_R : ℂ) * w') ^ 2] := by
  intro w' Y'
  let c : ℂ := (z' - 1) / (4 * z' ^ 2)
  have hc : c ≠ 0 := div_ne_zero (sub_ne_zero.2 hz1) (mul_ne_zero (by norm_num) (pow_ne_zero 2 hz'))
  dsimp only [ge_outToProj]
  rw [← ret_projPt_smul hc]
  congr 1
  have hrR : (ge_r : ℂ) * (ge_R : ℂ) = 1 := ge_r_mul_R_c
  funext i
  fin_cases i
  · simp [Pi.smul_apply, smul_eq_mul]
    dsimp only [c, w']
    field_simp [hz']
    rw [show (ge_R : ℂ) * (ge_r : ℂ) = 1 by rw [mul_comm, hrR]]
    ring
  · simp [Pi.smul_apply, smul_eq_mul]
    dsimp only [c, Y']
    have hmul : (Real.sqrt 2 : ℂ) * (ge_R : ℂ) * ((ge_r / 2 : ℂ) * (z' - z'⁻¹)) =
        (Real.sqrt 2 : ℂ) / 2 * (z' - z'⁻¹) := by
      calc
        (Real.sqrt 2 : ℂ) * (ge_R : ℂ) * ((ge_r / 2 : ℂ) * (z' - z'⁻¹))
            = (Real.sqrt 2 : ℂ) / 2 * ((ge_r : ℂ) * (ge_R : ℂ)) * (z' - z'⁻¹) := by ring
        _ = (Real.sqrt 2 : ℂ) / 2 * (z' - z'⁻¹) := by rw [hrR, mul_one]
    have hlhs : (Real.sqrt 2 : ℂ) * (ge_R : ℂ) *
        ((ge_r / 2 : ℂ) * (z' - z'⁻¹) *
          (Complex.I * ge_rhpSqrt ((ge_R : ℂ) ^ 2 - ((ge_r / 2 : ℂ) * (z' + z'⁻¹)) ^ 2))) =
        (Real.sqrt 2 : ℂ) / 2 * (z' - z'⁻¹) *
          (Complex.I * ge_rhpSqrt ((ge_R : ℂ) ^ 2 - ((ge_r / 2 : ℂ) * (z' + z'⁻¹)) ^ 2)) := by
      rw [← mul_assoc, hmul]
    rw [hlhs]
    field_simp [hz']
    ring
  · simp [Pi.smul_apply, smul_eq_mul]
    dsimp only [c, w']
    field_simp [hz']
    rw [show (ge_R : ℂ) * (ge_r : ℂ) = 1 by rw [mul_comm, hrR]]
    ring

lemma ge_outToProj_eq_quartic {z' : ℂ} (hz' : z' ≠ 0) (hz1 : z' ≠ 1)
    (hw' : (ge_r / 2 : ℂ) * (z' + z'⁻¹) ≠ 0) :
    let w' : ℂ := (ge_r / 2 : ℂ) * (z' + z'⁻¹)
    let Y' : ℂ := (ge_r / 2 : ℂ) * (z' - z'⁻¹) * (Complex.I * ge_rhpSqrt ((ge_R : ℂ) ^ 2 - w' ^ 2))
    ge_outToProj z' = ge_quarticToProj w'⁻¹ (Y' / w' ^ 2) := by
  intro w' Y'
  rw [ge_outToProj_eq_inv hz' hz1]
  show projPt ![((ge_R : ℂ) + w') * (1 - (ge_R : ℂ) * w'),
    (Real.sqrt 2 : ℂ) * (ge_R : ℂ) * Y', (1 - (ge_R : ℂ) * w') ^ 2] = _
  unfold ge_quarticToProj
  have hw2 : w' ^ 2 ≠ 0 := pow_ne_zero 2 hw'
  rw [← ret_projPt_smul hw2 (![((ge_R : ℂ) * w'⁻¹ + 1) * (w'⁻¹ - (ge_R : ℂ)),
    (Real.sqrt 2 : ℂ) * (ge_R : ℂ) * (Y' / w' ^ 2), (w'⁻¹ - (ge_R : ℂ)) ^ 2])]
  congr 1
  clear_value w' Y'
  refine ge_vec3_ext ?_ ?_ ?_
  · have hw0 : w' ≠ 0 := fun h => hw2 (by rw [h]; ring)
    show ((ge_R : ℂ) + w') * (1 - (ge_R : ℂ) * w') =
      w' ^ 2 * (((ge_R : ℂ) * w'⁻¹ + 1) * (w'⁻¹ - (ge_R : ℂ)))
    field_simp
  · have hw0 : w' ≠ 0 := fun h => hw2 (by rw [h]; ring)
    show (Real.sqrt 2 : ℂ) * (ge_R : ℂ) * Y' = w' ^ 2 * ((Real.sqrt 2 : ℂ) * (ge_R : ℂ) * (Y' / w' ^ 2))
    field_simp
  · have hw0 : w' ≠ 0 := fun h => hw2 (by rw [h]; ring)
    show (1 - (ge_R : ℂ) * w') ^ 2 = w' ^ 2 * (w'⁻¹ - (ge_R : ℂ)) ^ 2
    field_simp

lemma ge_projPt_coords_of_z2_ne_zero {v : Fin 3 → ℂ} (hv2 : v 2 ≠ 0) :
    projPt v (2, 2) ≠ 0 ∧
      projPt v (0, 2) / projPt v (2, 2) = v 0 / v 2 ∧
      projPt v (1, 2) / projPt v (2, 2) = v 1 / v 2 ∧
      projPt v = projPt ![v 0 / v 2, v 1 / v 2, 1] := by
  have hvne : v ≠ 0 := fun h => hv2 (congrFun h 2)
  have hden : (∑ j : Fin 3, v j * star (v j)) ≠ 0 := by
    intro h0
    have htr := hTr_projPt hvne
    simp only [hTr, projPt, h0, div_zero, Finset.sum_const_zero] at htr
    exact one_ne_zero htr.symm
  have hsv2 : star (v 2) ≠ 0 := star_ne_zero.2 hv2
  have hp22 : projPt v (2, 2) ≠ 0 := by
    simp only [projPt]
    exact div_ne_zero (mul_ne_zero hv2 hsv2) hden
  refine ⟨hp22, ?_, ?_, ?_⟩
  · simp only [projPt]
    field_simp [hden, hv2, hsv2]
  · simp only [projPt]
    field_simp [hden, hv2, hsv2]
  · rw [← ret_projPt_smul (inv_ne_zero hv2)]
    congr 1
    funext i
    fin_cases i
    · simp [div_eq_mul_inv, mul_comm]
    · simp [div_eq_mul_inv, mul_comm]
    · simp [inv_mul_cancel₀ hv2]

lemma ge_quarticToProj_eq_xy {x y : ℂ} (hx : x ≠ (ge_R : ℂ)) :
    let w : ℂ := ((ge_R : ℂ) * x + 1) / (x - (ge_R : ℂ))
    let Y : ℂ := 4 * (Real.sqrt 2 : ℂ) * (ge_R : ℂ) * y / (x - (ge_R : ℂ)) ^ 2
    ge_quarticToProj w Y = projPt ![x, y, 1] := by
  intro w Y
  have hden : x - (ge_R : ℂ) ≠ 0 := sub_ne_zero.2 hx
  have hR1 : (ge_R : ℂ) ^ 2 + 1 = 2 * (Real.sqrt 2 : ℂ) * (ge_R : ℂ) := ge_R_sq_add_one_c
  have hwR : w - (ge_R : ℂ) = 2 * (Real.sqrt 2 : ℂ) * (ge_R : ℂ) / (x - (ge_R : ℂ)) := by
    dsimp only [w]
    field_simp [hden]
    linear_combination hR1
  have hRw1 : (ge_R : ℂ) * w + 1 = 2 * (Real.sqrt 2 : ℂ) * (ge_R : ℂ) * x / (x - (ge_R : ℂ)) := by
    dsimp only [w]
    field_simp [hden]
    linear_combination x * hR1
  have hwR_ne : w - (ge_R : ℂ) ≠ 0 := by
    rw [hwR]
    refine div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ?_) ?_) hden
    · exact Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
    · exact Complex.ofReal_ne_zero.2 ge_R_pos.ne'
  unfold ge_quarticToProj
  rw [← ret_projPt_smul (pow_ne_zero 2 hwR_ne) ![x, y, 1]]
  congr 1
  refine ge_vec3_ext ?_ ?_ ?_
  · show ((ge_R : ℂ) * w + 1) * (w - (ge_R : ℂ)) = (w - (ge_R : ℂ)) ^ 2 * x
    rw [hwR, hRw1]
    field_simp
  · show (Real.sqrt 2 : ℂ) * (ge_R : ℂ) * Y = (w - (ge_R : ℂ)) ^ 2 * y
    rw [hwR]
    simp only [Y]
    field_simp
    ring
  · show (w - (ge_R : ℂ)) ^ 2 = (w - (ge_R : ℂ)) ^ 2 * 1
    ring

lemma ge_invProj_eq_xy {x y : ℂ} (hx : (ge_R : ℂ) * x + 1 ≠ 0) :
    let w' : ℂ := (x - (ge_R : ℂ)) / ((ge_R : ℂ) * x + 1)
    let Y' : ℂ := 4 * (Real.sqrt 2 : ℂ) * (ge_R : ℂ) * y / ((ge_R : ℂ) * x + 1) ^ 2
    projPt ![((ge_R : ℂ) + w') * (1 - (ge_R : ℂ) * w'),
      (Real.sqrt 2 : ℂ) * (ge_R : ℂ) * Y', (1 - (ge_R : ℂ) * w') ^ 2] = projPt ![x, y, 1] := by
  intro w' Y'
  have hR1 : (ge_R : ℂ) ^ 2 + 1 = 2 * (Real.sqrt 2 : ℂ) * (ge_R : ℂ) := ge_R_sq_add_one_c
  have h1Rw : 1 - (ge_R : ℂ) * w' = 2 * (Real.sqrt 2 : ℂ) * (ge_R : ℂ) / ((ge_R : ℂ) * x + 1) := by
    dsimp only [w']
    field_simp [hx]
    linear_combination hR1
  have hRw : (ge_R : ℂ) + w' = 2 * (Real.sqrt 2 : ℂ) * (ge_R : ℂ) * x / ((ge_R : ℂ) * x + 1) := by
    dsimp only [w']
    field_simp [hx]
    linear_combination x * hR1
  have h1Rw_ne : 1 - (ge_R : ℂ) * w' ≠ 0 := by
    rw [h1Rw]
    refine div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ?_) ?_) hx
    · exact Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
    · exact Complex.ofReal_ne_zero.2 ge_R_pos.ne'
  rw [← ret_projPt_smul (pow_ne_zero 2 h1Rw_ne) ![x, y, 1]]
  congr 1
  refine ge_vec3_ext ?_ ?_ ?_
  · show ((ge_R : ℂ) + w') * (1 - (ge_R : ℂ) * w') = (1 - (ge_R : ℂ) * w') ^ 2 * x
    rw [h1Rw, hRw]
    field_simp
  · show (Real.sqrt 2 : ℂ) * (ge_R : ℂ) * Y' = (1 - (ge_R : ℂ) * w') ^ 2 * y
    rw [h1Rw]
    simp only [Y']
    field_simp
    ring
  · show (1 - (ge_R : ℂ) * w') ^ 2 = (1 - (ge_R : ℂ) * w') ^ 2 * 1
    ring

lemma ge_recover_wY_from_quartic {w Y : ℂ} (hw : w ≠ (ge_R : ℂ)) :
    let P := ge_quarticToProj w Y
    P (2, 2) ≠ 0 ∧
      P (0, 2) / P (2, 2) ≠ (ge_R : ℂ) ∧
      ((ge_R : ℂ) * (P (0, 2) / P (2, 2)) + 1) / (P (0, 2) / P (2, 2) - (ge_R : ℂ)) = w ∧
      4 * (Real.sqrt 2 : ℂ) * (ge_R : ℂ) * (P (1, 2) / P (2, 2)) /
        (P (0, 2) / P (2, 2) - (ge_R : ℂ)) ^ 2 = Y := by
  intro P
  have hv2 : (w - (ge_R : ℂ)) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.2 hw)
  obtain ⟨hp22, hx, hy, _⟩ := ge_projPt_coords_of_z2_ne_zero
    (v := ![((ge_R : ℂ) * w + 1) * (w - (ge_R : ℂ)), (Real.sqrt 2 : ℂ) * (ge_R : ℂ) * Y,
      (w - (ge_R : ℂ)) ^ 2]) hv2
  change P (2, 2) ≠ 0 at hp22
  have hx' : P (0, 2) / P (2, 2) = ((ge_R : ℂ) * w + 1) / (w - (ge_R : ℂ)) := by
    have h1 : P (0, 2) / P (2, 2) = ((ge_R : ℂ) * w + 1) * (w - (ge_R : ℂ)) / (w - (ge_R : ℂ)) ^ 2 :=
      by simpa [P, ge_quarticToProj] using hx
    rw [h1]
    field_simp [sub_ne_zero.2 hw]
  have hy' : P (1, 2) / P (2, 2) = (Real.sqrt 2 : ℂ) * (ge_R : ℂ) * Y / (w - (ge_R : ℂ)) ^ 2 := by
    simpa [P, ge_quarticToProj] using hy
  have hR1 : (ge_R : ℂ) ^ 2 + 1 = 2 * (Real.sqrt 2 : ℂ) * (ge_R : ℂ) := ge_R_sq_add_one_c
  have hne_den : P (0, 2) / P (2, 2) - (ge_R : ℂ) ≠ 0 := by
    rw [hx']
    have hcalc : ((ge_R : ℂ) * w + 1) / (w - (ge_R : ℂ)) - (ge_R : ℂ) =
        2 * (Real.sqrt 2 : ℂ) * (ge_R : ℂ) / (w - (ge_R : ℂ)) := by
      field_simp [sub_ne_zero.2 hw]
      linear_combination hR1
    rw [hcalc]
    refine div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ?_) ?_) (sub_ne_zero.2 hw)
    · exact Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
    · exact Complex.ofReal_ne_zero.2 ge_R_pos.ne'
  have hRne : (ge_R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ge_R_pos.ne'
  have hsne : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
  refine ⟨hp22, sub_ne_zero.1 hne_den, ?_, ?_⟩
  · rw [hx']
    have hsub : ((ge_R : ℂ) * w + 1) / (w - (ge_R : ℂ)) - (ge_R : ℂ) =
        2 * (Real.sqrt 2 : ℂ) * (ge_R : ℂ) / (w - (ge_R : ℂ)) := by
      field_simp [sub_ne_zero.2 hw]
      linear_combination hR1
    rw [hsub]
    field_simp [sub_ne_zero.2 hw, hRne, hsne]
    linear_combination w * hR1
  · rw [hx', hy']
    have hsub : ((ge_R : ℂ) * w + 1) / (w - (ge_R : ℂ)) - (ge_R : ℂ) =
        2 * (Real.sqrt 2 : ℂ) * (ge_R : ℂ) / (w - (ge_R : ℂ)) := by
      field_simp [sub_ne_zero.2 hw]
      linear_combination hR1
    rw [hsub]
    field_simp [sub_ne_zero.2 hw, hRne, hsne]
    ring

lemma ge_recover_wY_from_out {z' : ℂ} (hz' : z' ≠ 0) (hz1 : z' ≠ 1) :
    let w' : ℂ := (ge_r / 2 : ℂ) * (z' + z'⁻¹)
    let Y' : ℂ := (ge_r / 2 : ℂ) * (z' - z'⁻¹) * (Complex.I * ge_rhpSqrt ((ge_R : ℂ) ^ 2 - w' ^ 2))
    let P := ge_outToProj z'
    P (2, 2) ≠ 0 ∧
      (ge_R : ℂ) * (P (0, 2) / P (2, 2)) + 1 ≠ 0 ∧
      (P (0, 2) / P (2, 2) - (ge_R : ℂ)) / ((ge_R : ℂ) * (P (0, 2) / P (2, 2)) + 1) = w' ∧
      4 * (Real.sqrt 2 : ℂ) * (ge_R : ℂ) * (P (1, 2) / P (2, 2)) /
        ((ge_R : ℂ) * (P (0, 2) / P (2, 2)) + 1) ^ 2 = Y' := by
  intro w' Y' P
  have hrR : (ge_r : ℂ) * (ge_R : ℂ) = 1 := ge_r_mul_R_c
  have h1Rw_ne : 1 - (ge_R : ℂ) * w' ≠ 0 := by
    intro h0
    have hcalc : -2 * z' * (1 - (ge_R : ℂ) * w') = (z' - 1) ^ 2 := by
      dsimp only [w']
      field_simp [hz']
      rw [show (ge_R : ℂ) * (ge_r : ℂ) = 1 by rw [mul_comm, hrR]]
      ring
    rw [h0, mul_zero] at hcalc
    exact hz1 (sub_eq_zero.1 (eq_zero_of_pow_eq_zero hcalc.symm))
  have hPeq : P = projPt ![((ge_R : ℂ) + w') * (1 - (ge_R : ℂ) * w'),
      (Real.sqrt 2 : ℂ) * (ge_R : ℂ) * Y', (1 - (ge_R : ℂ) * w') ^ 2] :=
    ge_outToProj_eq_inv hz' hz1
  obtain ⟨hp22, hx, hy, _⟩ := ge_projPt_coords_of_z2_ne_zero
    (v := ![((ge_R : ℂ) + w') * (1 - (ge_R : ℂ) * w'),
      (Real.sqrt 2 : ℂ) * (ge_R : ℂ) * Y', (1 - (ge_R : ℂ) * w') ^ 2])
    (pow_ne_zero 2 h1Rw_ne)
  rw [← hPeq] at hp22 hx hy
  have hx' : P (0, 2) / P (2, 2) = ((ge_R : ℂ) + w') / (1 - (ge_R : ℂ) * w') := by
    have h1 : P (0, 2) / P (2, 2) =
        ((ge_R : ℂ) + w') * (1 - (ge_R : ℂ) * w') / (1 - (ge_R : ℂ) * w') ^ 2 := by
      simpa using hx
    rw [h1]; field_simp [h1Rw_ne]
  have hy' : P (1, 2) / P (2, 2) = (Real.sqrt 2 : ℂ) * (ge_R : ℂ) * Y' / (1 - (ge_R : ℂ) * w') ^ 2 := by
    simpa using hy
  have hR1 : (ge_R : ℂ) ^ 2 + 1 = 2 * (Real.sqrt 2 : ℂ) * (ge_R : ℂ) := ge_R_sq_add_one_c
  have hden_ne : (ge_R : ℂ) * (P (0, 2) / P (2, 2)) + 1 ≠ 0 := by
    rw [hx']
    have hcalc : (ge_R : ℂ) * (((ge_R : ℂ) + w') / (1 - (ge_R : ℂ) * w')) + 1 =
        2 * (Real.sqrt 2 : ℂ) * (ge_R : ℂ) / (1 - (ge_R : ℂ) * w') := by
      field_simp [h1Rw_ne]
      linear_combination hR1
    rw [hcalc]
    refine div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ?_) ?_) h1Rw_ne
    · exact Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
    · exact Complex.ofReal_ne_zero.2 ge_R_pos.ne'
  have hRne : (ge_R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ge_R_pos.ne'
  have hsne : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
  refine ⟨hp22, hden_ne, ?_, ?_⟩
  · rw [hx']
    have hcalc : (ge_R : ℂ) * (((ge_R : ℂ) + w') / (1 - (ge_R : ℂ) * w')) + 1 =
        2 * (Real.sqrt 2 : ℂ) * (ge_R : ℂ) / (1 - (ge_R : ℂ) * w') := by
      field_simp [h1Rw_ne]
      linear_combination hR1
    rw [hcalc]
    field_simp [h1Rw_ne, hRne, hsne]
    linear_combination w' * hR1
  · rw [hx', hy']
    have hcalc : (ge_R : ℂ) * (((ge_R : ℂ) + w') / (1 - (ge_R : ℂ) * w')) + 1 =
        2 * (Real.sqrt 2 : ℂ) * (ge_R : ℂ) / (1 - (ge_R : ℂ) * w') := by
      field_simp [h1Rw_ne]
      linear_combination hR1
    rw [hcalc]
    field_simp [h1Rw_ne, hRne, hsne]
    ring

/-! ### 5. Four-cylinder forward map `gaussE_phi : segreT2 → gaussE` -/

noncomputable def ge_annulusY (w : ℂ) : ℂ :=
  Complex.I * (ge_R : ℂ) * w *
    ge_rhpSqrt (1 - (ge_r : ℂ) ^ 2 / w ^ 2) * ge_rhpSqrt (1 - w ^ 2 / (ge_R : ℂ) ^ 2)

noncomputable def ge_q1 (p : Fin 2 → ℂ) : HSpace 2 :=
  let t : ℝ := (p 1).im
  let ρ : ℝ := (1 - t) * ge_e0⁻¹ + t * ge_e0
  let z : ℂ := (ρ : ℂ) * p 0
  let w : ℂ := (ge_r / 2 : ℂ) * (z + z⁻¹)
  let uv : ℂ := (ge_r / 2 : ℂ) * (z - z⁻¹)
  let Y : ℂ := uv * (Complex.I * ge_rhpSqrt ((ge_R : ℂ) ^ 2 - w ^ 2))
  ge_quarticToProj w Y

noncomputable def ge_q2 (p : Fin 2 → ℂ) : HSpace 2 :=
  let t : ℝ := -(p 1).re
  let z0 : ℂ := ge_zbnd (p 0)
  let lam : ℝ := (1 - t) + t / Complex.normSq z0
  let w : ℂ := (lam : ℂ) * z0
  ge_quarticToProj w (ge_annulusY w)

noncomputable def ge_q3 (p : Fin 2 → ℂ) : HSpace 2 :=
  let t : ℝ := -(p 1).im
  let ρ' : ℝ := (1 - t) * ge_e0 + t * ge_e0⁻¹
  let z' : ℂ := (ρ' : ℂ) * star (p 0)
  ge_outToProj z'

noncomputable def ge_q4 (p : Fin 2 → ℂ) : HSpace 2 :=
  let t : ℝ := (p 1).re
  let z0 : ℂ := ge_zbnd (p 0)
  let lam : ℝ := (1 - t) / Complex.normSq z0 + t
  let w : ℂ := (lam : ℂ) * star z0
  ge_quarticToProj w (-ge_annulusY w)

noncomputable def gaussE_phi (p : Fin 2 → ℂ) : HSpace 2 :=
  if 0 ≤ (p 1).im then
    if 0 ≤ (p 1).re then ge_q1 p else ge_q2 p
  else
    if (p 1).re ≤ 0 then ge_q3 p else ge_q4 p

lemma ge_annulus_bounds {u : ℂ} (hu : ‖u‖ = 1) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let z0 := ge_zbnd u
    let w : ℂ := (((1 - t) + t / Complex.normSq z0 : ℝ) : ℂ) * z0
    ge_ellB ≤ ‖z0‖ ∧ ‖z0‖ ≤ 3 / 4 ∧
      ge_ellB ≤ ‖w‖ ∧ ‖w‖ ≤ ‖z0‖⁻¹ ∧ ‖w‖ ≤ ge_ellB⁻¹ ∧
      ‖w‖ < ge_R ∧ w ≠ 0 ∧
      0 < (1 - (ge_r : ℂ) ^ 2 / w ^ 2).re ∧
      0 < (1 - w ^ 2 / (ge_R : ℂ) ^ 2).re ∧
      (ge_annulusY w) ^ 2 = (w ^ 2 - (ge_r : ℂ) ^ 2) * (w ^ 2 - (ge_R : ℂ) ^ 2) := by
  intro z0 w
  obtain ⟨hzB, hzA⟩ := ge_norm_bounds_of_Q_eq_one (ge_Q_zbnd hu)
  have hzpos : 0 < ‖z0‖ := lt_of_lt_of_le ge_ellB_pos hzB
  have hns : Complex.normSq z0 = ‖z0‖ ^ 2 := Complex.normSq_eq_norm_sq z0
  have hinv_ge : 1 ≤ (Complex.normSq z0)⁻¹ := by
    rw [hns]
    have hlt1 : ‖z0‖ ^ 2 ≤ (3 / 4) ^ 2 := by nlinarith
    have hpos2 : 0 < ‖z0‖ ^ 2 := sq_pos_of_pos hzpos
    rw [one_le_inv₀ hpos2]
    linarith
  set lam : ℝ := (1 - t) + t / Complex.normSq z0
  have hlam1 : 1 ≤ lam := by
    dsimp only [lam]
    rw [div_eq_mul_inv]
    nlinarith
  have hlam2 : lam ≤ (Complex.normSq z0)⁻¹ := by
    dsimp only [lam]
    have hle : (1 - t) * 1 ≤ (1 - t) * (Complex.normSq z0)⁻¹ :=
      mul_le_mul_of_nonneg_left hinv_ge (by linarith)
    rw [div_eq_mul_inv]
    linarith
  have hnw : ‖w‖ = lam * ‖z0‖ := by
    dsimp only [w]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < lam)]
  have hwB : ge_ellB ≤ ‖w‖ := by
    rw [hnw]
    nlinarith [ge_ellB_pos]
  have hw_inv : ‖w‖ ≤ ‖z0‖⁻¹ := by
    rw [hnw]
    have : lam * ‖z0‖ ≤ (Complex.normSq z0)⁻¹ * ‖z0‖ := mul_le_mul_of_nonneg_right hlam2 (norm_nonneg z0)
    calc
      lam * ‖z0‖ ≤ (Complex.normSq z0)⁻¹ * ‖z0‖ := this
      _ = ‖z0‖⁻¹ := by rw [hns]; field_simp [hzpos.ne']
  have hw_Binv : ‖w‖ ≤ ge_ellB⁻¹ :=
    hw_inv.trans ((inv_le_inv₀ hzpos ge_ellB_pos).2 hzB)
  have hwR : ‖w‖ < ge_R := lt_of_le_of_lt hw_Binv ge_ellB_inv_lt_R
  have hw0 : w ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hwB
    linarith [ge_ellB_pos]
  have hre1 : 0 < (1 - (ge_r : ℂ) ^ 2 / w ^ 2).re := by
    refine ge_re_pos_of_norm_lt_one ?_
    rw [norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ge_r_pos]
    have hwpos : 0 < ‖w‖ := lt_of_lt_of_le ge_ellB_pos hwB
    rw [div_lt_one (sq_pos_of_pos hwpos)]
    have h1 : ge_r < ‖w‖ := lt_of_lt_of_le ge_ellB_gt_r hwB
    nlinarith [ge_r_pos]
  have hre2 : 0 < (1 - w ^ 2 / (ge_R : ℂ) ^ 2).re := by
    refine ge_re_pos_of_norm_lt_one ?_
    rw [norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ge_R_pos]
    rw [div_lt_one (sq_pos_of_pos ge_R_pos)]
    nlinarith [norm_nonneg w]
  have hY2 : (ge_annulusY w) ^ 2 = (w ^ 2 - (ge_r : ℂ) ^ 2) * (w ^ 2 - (ge_R : ℂ) ^ 2) := by
    unfold ge_annulusY
    calc
      (Complex.I * (ge_R : ℂ) * w * ge_rhpSqrt (1 - (ge_r : ℂ) ^ 2 / w ^ 2) *
          ge_rhpSqrt (1 - w ^ 2 / (ge_R : ℂ) ^ 2)) ^ 2
          = Complex.I ^ 2 * (ge_R : ℂ) ^ 2 * w ^ 2 *
              (ge_rhpSqrt (1 - (ge_r : ℂ) ^ 2 / w ^ 2)) ^ 2 *
              (ge_rhpSqrt (1 - w ^ 2 / (ge_R : ℂ) ^ 2)) ^ 2 := by ring
      _ = (-1) * (ge_R : ℂ) ^ 2 * w ^ 2 * (1 - (ge_r : ℂ) ^ 2 / w ^ 2) *
            (1 - w ^ 2 / (ge_R : ℂ) ^ 2) := by
            rw [Complex.I_sq, ge_rhpSqrt_sq hre1, ge_rhpSqrt_sq hre2]
      _ = (w ^ 2 - (ge_r : ℂ) ^ 2) * (w ^ 2 - (ge_R : ℂ) ^ 2) := by
            have hRne : (ge_R : ℂ) ≠ 0 := by exact_mod_cast ge_R_pos.ne'
            field_simp [hw0, hRne]
            ring
  exact ⟨hzB, hzA, hwB, hw_inv, hw_Binv, hwR, hw0, hre1, hre2, hY2⟩

lemma ge_in_bounds {u : ℂ} (hu : ‖u‖ = 1) {ρ : ℝ} (hρ1 : ge_e0⁻¹ ≤ ρ) (hρ2 : ρ ≤ ge_e0) :
    let z : ℂ := (ρ : ℂ) * u
    let w : ℂ := (ge_r / 2 : ℂ) * (z + z⁻¹)
    let uv : ℂ := (ge_r / 2 : ℂ) * (z - z⁻¹)
    let Y : ℂ := uv * (Complex.I * ge_rhpSqrt ((ge_R : ℂ) ^ 2 - w ^ 2))
    z ≠ 0 ∧ ‖z‖ = ρ ∧ ge_Q w ≤ 1 ∧ ‖w‖ ≤ 3 / 4 ∧ ‖w‖ < ge_R ∧
      0 < ((ge_R : ℂ) ^ 2 - w ^ 2).re ∧
      Y ^ 2 = (w ^ 2 - (ge_r : ℂ) ^ 2) * (w ^ 2 - (ge_R : ℂ) ^ 2) := by
  intro z w uv Y
  have hρpos : 0 < ρ := lt_of_lt_of_le ge_e0_inv_pos hρ1
  have hu_ne : u ≠ 0 := by intro h; simp [h] at hu
  have hz0 : z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 hρpos.ne') hu_ne
  have hnz : ‖z‖ = ρ := by
    dsimp only [z]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρpos, hu, mul_one]
  have hstar : star u = u⁻¹ := ge_star_eq_inv hu
  have hw_eq : w = (ge_r / 2 : ℂ) * ((ρ : ℂ) * u + ((ρ⁻¹ : ℝ) : ℂ) * star u) := by
    dsimp only [w, z]
    rw [hstar, mul_inv, Complex.ofReal_inv]
  have hQw : ge_Q w ≤ 1 := by
    rw [hw_eq]
    exact (ge_Q_ellipse_iff hρpos hu).2 ⟨hρ1, hρ2⟩
  have hnw : ‖w‖ ≤ 3 / 4 := ge_norm_le_of_Q_le_one hQw
  have hwR : ‖w‖ < ge_R := lt_of_le_of_lt hnw (by linarith [ge_sqrt2_gt_one, show ge_R = Real.sqrt 2 + 1 from rfl])
  have hre : 0 < ((ge_R : ℂ) ^ 2 - w ^ 2).re := ge_re_pos_R_sq_sub hwR
  have huv2 : w ^ 2 - uv ^ 2 = (ge_r : ℂ) ^ 2 := by
    dsimp only [w, uv]
    field_simp [hz0]
    ring
  have hY2 : Y ^ 2 = (w ^ 2 - (ge_r : ℂ) ^ 2) * (w ^ 2 - (ge_R : ℂ) ^ 2) := by
    have hS2 : (ge_rhpSqrt ((ge_R : ℂ) ^ 2 - w ^ 2)) ^ 2 = (ge_R : ℂ) ^ 2 - w ^ 2 :=
      ge_rhpSqrt_sq hre
    dsimp only [Y]
    calc
      (uv * (Complex.I * ge_rhpSqrt ((ge_R : ℂ) ^ 2 - w ^ 2))) ^ 2
          = uv ^ 2 * (Complex.I ^ 2 * (ge_rhpSqrt ((ge_R : ℂ) ^ 2 - w ^ 2)) ^ 2) := by ring
      _ = uv ^ 2 * (-1 * ((ge_R : ℂ) ^ 2 - w ^ 2)) := by rw [Complex.I_sq, hS2]
      _ = (w ^ 2 - (ge_r : ℂ) ^ 2) * (w ^ 2 - (ge_R : ℂ) ^ 2) := by
            linear_combination ((ge_R : ℂ) ^ 2 - w ^ 2) * huv2
  exact ⟨hz0, hnz, hQw, hnw, hwR, hre, hY2⟩

private lemma ge_re_pos_one_sub_r_div {w : ℂ} (hw : ge_ellB ≤ ‖w‖) :
    0 < (1 - (ge_r : ℂ) ^ 2 / w ^ 2).re := by
  refine ge_re_pos_of_norm_lt_one ?_
  rw [norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ge_r_pos,
    div_lt_one (sq_pos_of_pos (lt_of_lt_of_le ge_ellB_pos hw))]
  have h1 : ge_r < ‖w‖ := lt_of_lt_of_le ge_ellB_gt_r hw
  nlinarith [ge_r_pos]

private lemma ge_re_pos_one_sub_div_R {w : ℂ} (hw : ‖w‖ < ge_R) :
    0 < (1 - w ^ 2 / (ge_R : ℂ) ^ 2).re := by
  refine ge_re_pos_of_norm_lt_one ?_
  rw [norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ge_R_pos,
    div_lt_one (sq_pos_of_pos ge_R_pos)]
  nlinarith [norm_nonneg w]

lemma ge_q1_eq_q2 {p : Fin 2 → ℂ} (hp : p ∈ segreT2) (hq : p 1 = Complex.I) :
    ge_q1 p = ge_q2 p := by
  have hu : ‖p 0‖ = 1 := hp 0
  have he : 1 < ge_e0 := ge_e0_gt_one
  obtain ⟨hwne, hre_uv, hsq_uv⟩ := ge_uv_div_w_re_pos he hu
  set w := ge_zbnd (p 0)
  set uv : ℂ := (ge_r / 2 : ℂ) * ((ge_e0 : ℂ) * p 0 - (ge_e0⁻¹ : ℂ) * star (p 0))
  have hw_def : w = (ge_r / 2 : ℂ) * ((ge_e0 : ℂ) * p 0 + ((ge_e0⁻¹ : ℝ) : ℂ) * star (p 0)) := by
    unfold w ge_zbnd; simp [Complex.ofReal_inv]
  have hwB : ge_ellB ≤ ‖w‖ := (ge_norm_bounds_of_Q_eq_one (ge_Q_zbnd hu)).1
  have hre1 : 0 < (1 - (ge_r : ℂ) ^ 2 / w ^ 2).re := ge_re_pos_one_sub_r_div hwB
  have hsqrt1 : ge_rhpSqrt (1 - (ge_r : ℂ) ^ 2 / w ^ 2) = uv / w := by
    have h1 := ge_rhpSqrt_unique (by rw [← hw_def]; exact hre1) hsq_uv hre_uv
    rw [← hw_def, Complex.ofReal_inv] at h1
    exact h1.symm
  have hwR : ‖w‖ < ge_R := by
    have hle := ge_norm_le_of_Q_le_one (ge_Q_zbnd hu).le
    unfold ge_R
    linarith [ge_sqrt2_gt_one]
  have hR_pos : 0 < ge_R := ge_R_pos
  have hre_Rdiv : 0 < (1 - w ^ 2 / (ge_R : ℂ) ^ 2).re := ge_re_pos_one_sub_div_R hwR
  have hsqrt2 : (ge_R : ℂ) * ge_rhpSqrt (1 - w ^ 2 / (ge_R : ℂ) ^ 2) =
      ge_rhpSqrt ((ge_R : ℂ) ^ 2 - w ^ 2) := by
    rw [← ge_rhpSqrt_mul_real hR_pos hre_Rdiv]
    congr 1
    have hne : (ge_R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR_pos.ne'
    field_simp [hne]
  have hY : uv * (Complex.I * ge_rhpSqrt ((ge_R : ℂ) ^ 2 - w ^ 2)) = ge_annulusY w := by
    unfold ge_annulusY
    rw [hsqrt1, ← hsqrt2]
    have h1 : Complex.I * (ge_R : ℂ) * w * (uv / w) = uv * Complex.I * (ge_R : ℂ) := by
      have hw0 : w ≠ 0 := by rw [hw_def]; exact hwne
      rw [mul_div_assoc', div_eq_iff hw0]
      ring
    calc
      uv * (Complex.I * ((ge_R : ℂ) * ge_rhpSqrt (1 - w ^ 2 / (ge_R : ℂ) ^ 2)))
          = uv * Complex.I * (ge_R : ℂ) * ge_rhpSqrt (1 - w ^ 2 / (ge_R : ℂ) ^ 2) := by ring
      _ = Complex.I * (ge_R : ℂ) * w * (uv / w) * ge_rhpSqrt (1 - w ^ 2 / (ge_R : ℂ) ^ 2) := by rw [h1]
  have hstar : star (p 0) = (p 0)⁻¹ := ge_star_eq_inv hu
  have hze : ((ge_e0 : ℂ) * p 0)⁻¹ = (ge_e0⁻¹ : ℂ) * star (p 0) := by
    rw [hstar, mul_inv, mul_comm]
  simp only [ge_q1, ge_q2, hq, Complex.I_im, Complex.I_re, sub_self, zero_mul, one_mul, zero_add,
    neg_zero, zero_div, add_zero, sub_zero, Complex.ofReal_one]
  change ge_quarticToProj ((ge_r / 2 : ℂ) * ((ge_e0 : ℂ) * p 0 + ((ge_e0 : ℂ) * p 0)⁻¹))
      ((ge_r / 2 : ℂ) * ((ge_e0 : ℂ) * p 0 - ((ge_e0 : ℂ) * p 0)⁻¹) *
        (Complex.I * ge_rhpSqrt ((ge_R : ℂ) ^ 2 -
          ((ge_r / 2 : ℂ) * ((ge_e0 : ℂ) * p 0 + ((ge_e0 : ℂ) * p 0)⁻¹)) ^ 2))) =
    ge_quarticToProj w (ge_annulusY w)
  have hw_eq : (ge_r / 2 : ℂ) * ((ge_e0 : ℂ) * p 0 + ((ge_e0 : ℂ) * p 0)⁻¹) = w := by
    rw [hze]; rfl
  have huv_eq : (ge_r / 2 : ℂ) * ((ge_e0 : ℂ) * p 0 - ((ge_e0 : ℂ) * p 0)⁻¹) = uv := by
    rw [hze]
  rw [hw_eq, huv_eq, hY]

lemma ge_q4_eq_q1 {p : Fin 2 → ℂ} (hp : p ∈ segreT2) (hq : p 1 = 1) :
    ge_q4 p = ge_q1 p := by
  have hu : ‖p 0‖ = 1 := hp 0
  have hus : ‖star (p 0)‖ = 1 := by simpa [norm_star] using hu
  obtain ⟨hwne, hre_uv, hsq_uv⟩ := ge_uv_div_w_re_pos ge_e0_gt_one hus
  set w := star (ge_zbnd (p 0))
  have hw_eq : w = (ge_r / 2 : ℂ) * ((ge_e0 : ℂ) * star (p 0) + ((ge_e0⁻¹ : ℝ) : ℂ) * star (star (p 0))) := by
    dsimp only [w]; rw [← ge_zbnd_star]; unfold ge_zbnd; simp [Complex.ofReal_inv]
  set uv' : ℂ := (ge_r / 2 : ℂ) * ((ge_e0 : ℂ) * star (p 0) - ((ge_e0⁻¹ : ℝ) : ℂ) * p 0)
  have hwB : ge_ellB ≤ ‖w‖ := by
    have hQw : ge_Q w = 1 := by rw [ge_Q_star]; exact ge_Q_zbnd hu
    exact (ge_norm_bounds_of_Q_eq_one hQw).1
  have hre1 : 0 < (1 - (ge_r : ℂ) ^ 2 / w ^ 2).re := ge_re_pos_one_sub_r_div hwB
  have hsqrt1 : ge_rhpSqrt (1 - (ge_r : ℂ) ^ 2 / w ^ 2) = uv' / w := by
    have h1 := ge_rhpSqrt_unique (by rw [← hw_eq]; exact hre1) hsq_uv hre_uv
    rw [← hw_eq, star_star] at h1
    exact h1.symm
  have hwR : ‖w‖ < ge_R := by
    have hQw : ge_Q w = 1 := by rw [ge_Q_star]; exact ge_Q_zbnd hu
    have hle := ge_norm_le_of_Q_le_one hQw.le
    unfold ge_R; linarith [ge_sqrt2_gt_one]
  have hR_pos : 0 < ge_R := ge_R_pos
  have hre_Rdiv : 0 < (1 - w ^ 2 / (ge_R : ℂ) ^ 2).re := ge_re_pos_one_sub_div_R hwR
  have hsqrt2 : (ge_R : ℂ) * ge_rhpSqrt (1 - w ^ 2 / (ge_R : ℂ) ^ 2) =
      ge_rhpSqrt ((ge_R : ℂ) ^ 2 - w ^ 2) := by
    rw [← ge_rhpSqrt_mul_real hR_pos hre_Rdiv]
    congr 1
    have hne : (ge_R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR_pos.ne'
    field_simp [hne]
  have hwne' : w ≠ 0 := by rw [hw_eq]; exact hwne
  have hY : -ge_annulusY w = (-uv') * (Complex.I * ge_rhpSqrt ((ge_R : ℂ) ^ 2 - w ^ 2)) := by
    unfold ge_annulusY
    rw [hsqrt1, ← hsqrt2]
    have h1 : Complex.I * (ge_R : ℂ) * w * (uv' / w) = uv' * Complex.I * (ge_R : ℂ) := by
      field_simp [hwne']
    calc
      -(Complex.I * (ge_R : ℂ) * w * (uv' / w) * ge_rhpSqrt (1 - w ^ 2 / (ge_R : ℂ) ^ 2))
          = -(uv' * Complex.I * (ge_R : ℂ) * ge_rhpSqrt (1 - w ^ 2 / (ge_R : ℂ) ^ 2)) := by rw [h1]
      _ = (-uv') * (Complex.I * ((ge_R : ℂ) * ge_rhpSqrt (1 - w ^ 2 / (ge_R : ℂ) ^ 2))) := by ring
  have hstar : star (p 0) = (p 0)⁻¹ := ge_star_eq_inv hu
  have hlam1 : ((1 - (1 : ℝ) : ℝ) / Complex.normSq (ge_zbnd (p 0)) + 1 : ℝ) = 1 := by ring
  unfold ge_q4 ge_q1
  simp only [hq, Complex.one_re, Complex.one_im, Complex.ofReal_one, one_mul, sub_self,
    zero_mul, add_zero, zero_div, zero_add, sub_zero]
  have hw_in : (ge_r / 2 : ℂ) * (((ge_e0⁻¹ : ℝ) : ℂ) * p 0 + (((ge_e0⁻¹ : ℝ) : ℂ) * p 0)⁻¹) = w := by
    rw [hw_eq, star_involutive, hstar, mul_inv, Complex.ofReal_inv, inv_inv]; ring
  have huv_in : (ge_r / 2 : ℂ) * (((ge_e0⁻¹ : ℝ) : ℂ) * p 0 - (((ge_e0⁻¹ : ℝ) : ℂ) * p 0)⁻¹) = -uv' := by
    dsimp only [uv']
    rw [hstar, mul_inv, Complex.ofReal_inv, inv_inv]; ring
  change ge_quarticToProj (star (ge_zbnd (p 0))) (-ge_annulusY (star (ge_zbnd (p 0)))) =
    ge_quarticToProj ((ge_r / 2 : ℂ) * (((ge_e0⁻¹ : ℝ) : ℂ) * p 0 + (((ge_e0⁻¹ : ℝ) : ℂ) * p 0)⁻¹))
      ((ge_r / 2 : ℂ) * (((ge_e0⁻¹ : ℝ) : ℂ) * p 0 - (((ge_e0⁻¹ : ℝ) : ℂ) * p 0)⁻¹) *
        (Complex.I * ge_rhpSqrt ((ge_R : ℂ) ^ 2 -
          ((ge_r / 2 : ℂ) * (((ge_e0⁻¹ : ℝ) : ℂ) * p 0 + (((ge_e0⁻¹ : ℝ) : ℂ) * p 0)⁻¹)) ^ 2)))
  change ge_quarticToProj w (-ge_annulusY w) = _
  rw [hw_in, huv_in, hY]

lemma ge_q2_eq_q3 {p : Fin 2 → ℂ} (hp : p ∈ segreT2) (hq : p 1 = -1) :
    ge_q2 p = ge_q3 p := by
  have hu : ‖p 0‖ = 1 := hp 0
  have hus : ‖star (p 0)‖ = 1 := by simpa [norm_star] using hu
  have hu_ne : p 0 ≠ 0 := by intro h; simp [h] at hu
  obtain ⟨hw'ne, hre_uv', hsq_uv'⟩ := ge_uv_div_w_re_pos ge_e0_gt_one hus
  set z' : ℂ := (ge_e0 : ℂ) * star (p 0)
  have hz'0 : z' ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 ge_e0_pos.ne') (star_ne_zero.2 hu_ne)
  have hz'1 : z' ≠ 1 := by
    intro h1
    have hn := congrArg norm h1
    simp only [z', norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ge_e0_pos, norm_star,
      hu, mul_one, norm_one] at hn
    exact ge_e0_gt_one.ne' hn
  set w' : ℂ := (ge_r / 2 : ℂ) * (z' + z'⁻¹)
  set uv' : ℂ := (ge_r / 2 : ℂ) * (z' - z'⁻¹)
  have hw'_form : w' = (ge_r / 2 : ℂ) * ((ge_e0 : ℂ) * star (p 0) + ((ge_e0⁻¹ : ℝ) : ℂ) * star (star (p 0))) := by
    dsimp only [w', z']
    rw [star_involutive, ge_star_eq_inv hu, mul_inv, Complex.ofReal_inv, inv_inv, mul_comm]
  have huv'_form : uv' = (ge_r / 2 : ℂ) * ((ge_e0 : ℂ) * star (p 0) - ((ge_e0⁻¹ : ℝ) : ℂ) * star (star (p 0))) := by
    dsimp only [uv', z']
    rw [star_involutive, ge_star_eq_inv hu, mul_inv, Complex.ofReal_inv, inv_inv, mul_comm]
  have hw'ne' : w' ≠ 0 := by rw [hw'_form]; exact hw'ne
  have hw'_star : w' = star (ge_zbnd (p 0)) := by
    rw [hw'_form, ← ge_zbnd_star]; unfold ge_zbnd; simp [Complex.ofReal_inv]
  have hw'B : ge_ellB ≤ ‖w'‖ := by
    have hQw' : ge_Q w' = 1 := by rw [hw'_star, ge_Q_star]; exact ge_Q_zbnd hu
    exact (ge_norm_bounds_of_Q_eq_one hQw').1
  have hre_w' : 0 < (1 - (ge_r : ℂ) ^ 2 / w' ^ 2).re := ge_re_pos_one_sub_r_div hw'B
  have hsqrt_w : ge_rhpSqrt (1 - (ge_r : ℂ) ^ 2 / w' ^ 2) = uv' / w' := by
    have h1 := ge_rhpSqrt_unique (by rw [← hw'_form]; exact hre_w') hsq_uv' hre_uv'
    rw [← hw'_form, ← huv'_form] at h1
    exact h1.symm
  set z0 : ℂ := ge_zbnd (p 0)
  have hz0_ne : z0 ≠ 0 := ge_zbnd_ne_zero hu
  have hns : (Complex.normSq z0 : ℂ) = z0 * star z0 := by
    rw [Complex.star_def, Complex.mul_conj]
  have hw_eq : ((Complex.normSq z0)⁻¹ : ℂ) * z0 = w'⁻¹ := by
    rw [hw'_star, hns]
    field_simp [hz0_ne, star_ne_zero.2 hz0_ne]
  set w : ℂ := w'⁻¹
  have hw_inv : w⁻¹ = w' := inv_inv w'
  have h1 : 1 - (ge_r : ℂ) ^ 2 / w ^ 2 = ((ge_r : ℂ) ^ 2) * ((ge_R : ℂ) ^ 2 - w' ^ 2) := by
    have hrR : (ge_r : ℂ) * (ge_R : ℂ) = 1 := ge_r_mul_R_c
    calc
      1 - (ge_r : ℂ) ^ 2 / w ^ 2 = 1 - (ge_r : ℂ) ^ 2 * w' ^ 2 := by
            dsimp only [w]; rw [inv_pow, div_inv_eq_mul]
      _ = ((ge_r : ℂ) * (ge_R : ℂ)) ^ 2 - (ge_r : ℂ) ^ 2 * w' ^ 2 := by rw [hrR, one_pow]
      _ = (ge_r : ℂ) ^ 2 * ((ge_R : ℂ) ^ 2 - w' ^ 2) := by ring
  have hw'R : ‖w'‖ < ge_R := by
    have hQw' : ge_Q w' = 1 := by rw [hw'_star, ge_Q_star]; exact ge_Q_zbnd hu
    have hle := ge_norm_le_of_Q_le_one hQw'.le
    unfold ge_R; linarith [ge_sqrt2_gt_one]
  have hreR' : 0 < ((ge_R : ℂ) ^ 2 - w' ^ 2).re := ge_re_pos_R_sq_sub hw'R
  have hsqrt_1 : (ge_R : ℂ) * ge_rhpSqrt (1 - (ge_r : ℂ) ^ 2 / w ^ 2) =
      ge_rhpSqrt ((ge_R : ℂ) ^ 2 - w' ^ 2) := by
    rw [h1, ge_rhpSqrt_mul_real ge_r_pos hreR', ← mul_assoc, mul_comm (ge_R : ℂ), ge_r_mul_R_c, one_mul]
  have h2 : 1 - w ^ 2 / (ge_R : ℂ) ^ 2 = 1 - (ge_r : ℂ) ^ 2 / w' ^ 2 := by
    have hrR : (ge_r : ℂ) * (ge_R : ℂ) = 1 := ge_r_mul_R_c
    have hrR2 : (ge_r : ℂ) ^ 2 * (ge_R : ℂ) ^ 2 = 1 := by rw [← mul_pow, hrR, one_pow]
    dsimp only [w]
    rw [inv_pow]
    have hRne : (ge_R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ge_R_pos.ne'
    field_simp [hw'ne', hRne]
    linear_combination hrR2
  have hsqrt_2 : ge_rhpSqrt (1 - w ^ 2 / (ge_R : ℂ) ^ 2) = uv' * w := by
    rw [h2, hsqrt_w, div_eq_mul_inv]
  have hY : ge_annulusY w =
      (uv' * (Complex.I * ge_rhpSqrt ((ge_R : ℂ) ^ 2 - w' ^ 2))) / w' ^ 2 := by
    unfold ge_annulusY
    rw [show Complex.I * (ge_R : ℂ) * w * ge_rhpSqrt (1 - (ge_r : ℂ) ^ 2 / w ^ 2) *
        ge_rhpSqrt (1 - w ^ 2 / (ge_R : ℂ) ^ 2) =
        Complex.I * w * ((ge_R : ℂ) * ge_rhpSqrt (1 - (ge_r : ℂ) ^ 2 / w ^ 2)) *
        ge_rhpSqrt (1 - w ^ 2 / (ge_R : ℂ) ^ 2) by ring, hsqrt_1, hsqrt_2]
    dsimp only [w]
    field_simp [hw'ne']
  unfold ge_q2 ge_q3
  simp only [hq, Complex.neg_re, Complex.one_re, Complex.neg_im, Complex.one_im]
  have hlam2 : ((1 - -(-1 : ℝ)) + -(-1 : ℝ) / Complex.normSq z0 : ℝ) =
      (Complex.normSq z0)⁻¹ := by ring
  have hρ3 : ((1 - -(-0 : ℝ)) * ge_e0 + -(-0 : ℝ) * ge_e0⁻¹ : ℝ) = ge_e0 := by ring
  simp only [sub_neg_eq_add, neg_zero, sub_zero, zero_mul, add_zero, one_mul]
  rw [show (1 + -1 + - -1 / Complex.normSq (ge_zbnd (p 0)) : ℝ) = (Complex.normSq z0)⁻¹ by ring,
    Complex.ofReal_inv]
  change ge_quarticToProj (((Complex.normSq z0)⁻¹ : ℂ) * z0)
      (ge_annulusY (((Complex.normSq z0)⁻¹ : ℂ) * z0)) = ge_outToProj z'
  rw [hw_eq, hY, ge_outToProj_eq_quartic hz'0 hz'1 hw'ne']

lemma ge_q3_eq_q4 {p : Fin 2 → ℂ} (hp : p ∈ segreT2) (hq : p 1 = -Complex.I) :
    ge_q3 p = ge_q4 p := by
  have hu : ‖p 0‖ = 1 := hp 0
  have hu_ne : p 0 ≠ 0 := by intro h; simp [h] at hu
  obtain ⟨hw'ne, hre_uv', hsq_uv'⟩ := ge_uv_div_w_re_pos ge_e0_gt_one hu
  set z' : ℂ := ((ge_e0⁻¹ : ℝ) : ℂ) * star (p 0)
  have hz'0 : z' ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 ge_e0_inv_pos.ne') (star_ne_zero.2 hu_ne)
  have hz'1 : z' ≠ 1 := by
    intro h1
    have hn := congrArg norm h1
    simp only [z', norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ge_e0_inv_pos,
      norm_star, hu, mul_one, norm_one] at hn
    exact ge_e0_inv_lt_one.ne hn
  set w' : ℂ := (ge_r / 2 : ℂ) * (z' + z'⁻¹)
  set uv' : ℂ := (ge_r / 2 : ℂ) * (z' - z'⁻¹)
  have hw'_form : w' = (ge_r / 2 : ℂ) * ((ge_e0 : ℂ) * p 0 + ((ge_e0⁻¹ : ℝ) : ℂ) * star (p 0)) := by
    dsimp only [w', z']
    rw [ge_star_eq_inv hu, mul_inv, Complex.ofReal_inv, inv_inv, inv_inv]
    ring
  have huv'_form : -uv' = (ge_r / 2 : ℂ) * ((ge_e0 : ℂ) * p 0 - ((ge_e0⁻¹ : ℝ) : ℂ) * star (p 0)) := by
    dsimp only [uv', z']
    rw [ge_star_eq_inv hu, mul_inv, Complex.ofReal_inv, inv_inv, inv_inv]
    ring
  have hw'ne' : w' ≠ 0 := by rw [hw'_form]; exact hw'ne
  have hw'_z0 : w' = ge_zbnd (p 0) := by
    rw [hw'_form]; unfold ge_zbnd; simp [Complex.ofReal_inv]
  have hw'B : ge_ellB ≤ ‖w'‖ := by
    have hQw' : ge_Q w' = 1 := by rw [hw'_z0]; exact ge_Q_zbnd hu
    exact (ge_norm_bounds_of_Q_eq_one hQw').1
  have hre_w' : 0 < (1 - (ge_r : ℂ) ^ 2 / w' ^ 2).re := ge_re_pos_one_sub_r_div hw'B
  have hsqrt_w : ge_rhpSqrt (1 - (ge_r : ℂ) ^ 2 / w' ^ 2) = (-uv') / w' := by
    have h1 := ge_rhpSqrt_unique (by rw [← hw'_form]; exact hre_w') hsq_uv' hre_uv'
    rw [← hw'_form, ← huv'_form] at h1
    exact h1.symm
  set z0 : ℂ := ge_zbnd (p 0)
  have hz0_ne : z0 ≠ 0 := ge_zbnd_ne_zero hu
  have hns : (Complex.normSq z0 : ℂ) = z0 * star z0 := by
    rw [Complex.star_def, Complex.mul_conj]
  have hw_eq : (((Complex.normSq z0)⁻¹ : ℝ) : ℂ) * star z0 = w'⁻¹ := by
    rw [Complex.ofReal_inv, hw'_z0, hns]
    field_simp [hz0_ne, star_ne_zero.2 hz0_ne]
  set w : ℂ := w'⁻¹
  have h1 : 1 - (ge_r : ℂ) ^ 2 / w ^ 2 = ((ge_r : ℂ) ^ 2) * ((ge_R : ℂ) ^ 2 - w' ^ 2) := by
    have hrR : (ge_r : ℂ) * (ge_R : ℂ) = 1 := ge_r_mul_R_c
    calc
      1 - (ge_r : ℂ) ^ 2 / w ^ 2 = 1 - (ge_r : ℂ) ^ 2 * w' ^ 2 := by
            dsimp only [w]; rw [inv_pow, div_inv_eq_mul]
      _ = ((ge_r : ℂ) * (ge_R : ℂ)) ^ 2 - (ge_r : ℂ) ^ 2 * w' ^ 2 := by rw [hrR, one_pow]
      _ = (ge_r : ℂ) ^ 2 * ((ge_R : ℂ) ^ 2 - w' ^ 2) := by ring
  have hw'R : ‖w'‖ < ge_R := by
    have hQw' : ge_Q w' = 1 := by rw [hw'_z0]; exact ge_Q_zbnd hu
    have hle := ge_norm_le_of_Q_le_one hQw'.le
    unfold ge_R; linarith [ge_sqrt2_gt_one]
  have hreR' : 0 < ((ge_R : ℂ) ^ 2 - w' ^ 2).re := ge_re_pos_R_sq_sub hw'R
  have hsqrt_1 : (ge_R : ℂ) * ge_rhpSqrt (1 - (ge_r : ℂ) ^ 2 / w ^ 2) =
      ge_rhpSqrt ((ge_R : ℂ) ^ 2 - w' ^ 2) := by
    rw [h1, ge_rhpSqrt_mul_real ge_r_pos hreR', ← mul_assoc, mul_comm (ge_R : ℂ), ge_r_mul_R_c, one_mul]
  have h2 : 1 - w ^ 2 / (ge_R : ℂ) ^ 2 = 1 - (ge_r : ℂ) ^ 2 / w' ^ 2 := by
    have hrR : (ge_r : ℂ) * (ge_R : ℂ) = 1 := ge_r_mul_R_c
    have hrR2 : (ge_r : ℂ) ^ 2 * (ge_R : ℂ) ^ 2 = 1 := by rw [← mul_pow, hrR, one_pow]
    dsimp only [w]
    rw [inv_pow]
    have hRne : (ge_R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ge_R_pos.ne'
    field_simp [hw'ne', hRne]
    linear_combination hrR2
  have hsqrt_2 : ge_rhpSqrt (1 - w ^ 2 / (ge_R : ℂ) ^ 2) = (-uv') * w := by
    rw [h2, hsqrt_w, div_eq_mul_inv]
  have hY : -ge_annulusY w =
      (uv' * (Complex.I * ge_rhpSqrt ((ge_R : ℂ) ^ 2 - w' ^ 2))) / w' ^ 2 := by
    unfold ge_annulusY
    rw [show -(Complex.I * (ge_R : ℂ) * w * ge_rhpSqrt (1 - (ge_r : ℂ) ^ 2 / w ^ 2) *
        ge_rhpSqrt (1 - w ^ 2 / (ge_R : ℂ) ^ 2)) =
        -(Complex.I * w * ((ge_R : ℂ) * ge_rhpSqrt (1 - (ge_r : ℂ) ^ 2 / w ^ 2)) *
        ge_rhpSqrt (1 - w ^ 2 / (ge_R : ℂ) ^ 2)) by ring, hsqrt_1, hsqrt_2]
    dsimp only [w]
    field_simp [hw'ne']
  unfold ge_q3 ge_q4
  simp only [hq, Complex.neg_im, Complex.I_im, neg_neg, sub_self, zero_mul, zero_add,
    one_mul, Complex.neg_re, Complex.I_re, neg_zero, sub_zero, one_div, add_zero]
  rw [ge_outToProj_eq_quartic hz'0 hz'1 hw'ne']
  change ge_quarticToProj w'⁻¹ ((uv' * (Complex.I * ge_rhpSqrt ((ge_R : ℂ) ^ 2 - w' ^ 2))) / w' ^ 2) =
    ge_quarticToProj ((((Complex.normSq z0)⁻¹ : ℝ) : ℂ) * star z0)
      (-ge_annulusY ((((Complex.normSq z0)⁻¹ : ℝ) : ℂ) * star z0))
  rw [hw_eq, hY]

lemma ge_unit_circle_eq_one_or_neg_one {q : ℂ} (hq : ‖q‖ = 1) (him : q.im = 0) :
    q = 1 ∨ q = -1 := by
  have hsq : q.re ^ 2 = 1 := by
    have h1 := Complex.normSq_eq_norm_sq q
    have h2 := Complex.normSq_apply q
    rw [hq] at h1
    rw [him] at h2
    nlinarith
  rcases sq_eq_one_iff.1 hsq with hr | hr
  · left; exact Complex.ext (by simpa using hr) (by simpa using him)
  · right; exact Complex.ext (by simpa using hr) (by simpa using him)

lemma ge_unit_circle_eq_I_or_neg_I {q : ℂ} (hq : ‖q‖ = 1) (hre : q.re = 0) :
    q = Complex.I ∨ q = -Complex.I := by
  have hsq : q.im ^ 2 = 1 := by
    have h1 := Complex.normSq_eq_norm_sq q
    have h2 := Complex.normSq_apply q
    rw [hq] at h1
    rw [hre] at h2
    nlinarith
  rcases sq_eq_one_iff.1 hsq with hi | hi
  · left; exact Complex.ext (by simpa using hre) (by simpa using hi)
  · right; exact Complex.ext (by simpa using hre) (by simpa using hi)

lemma ge_phi_eq_on_quadrants {p : Fin 2 → ℂ} (hp : p ∈ segreT2) :
    (0 ≤ (p 1).re ∧ 0 ≤ (p 1).im → gaussE_phi p = ge_q1 p) ∧
    ((p 1).re ≤ 0 ∧ 0 ≤ (p 1).im → gaussE_phi p = ge_q2 p) ∧
    ((p 1).re ≤ 0 ∧ (p 1).im ≤ 0 → gaussE_phi p = ge_q3 p) ∧
    (0 ≤ (p 1).re ∧ (p 1).im ≤ 0 → gaussE_phi p = ge_q4 p) := by
  have hq : ‖p 1‖ = 1 := hp 1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨hr, hi⟩
    simp [gaussE_phi, hr, hi]
  · rintro ⟨hr, hi⟩
    unfold gaussE_phi
    rw [if_pos hi]
    by_cases hr0 : 0 ≤ (p 1).re
    · rw [if_pos hr0]
      have hre0 : (p 1).re = 0 := le_antisymm hr hr0
      rcases ge_unit_circle_eq_I_or_neg_I hq hre0 with hI | hI
      · exact ge_q1_eq_q2 hp hI
      · rw [hI] at hi; simp at hi; linarith
    · rw [if_neg hr0]
  · rintro ⟨hr, hi⟩
    unfold gaussE_phi
    by_cases hi0 : 0 ≤ (p 1).im
    · rw [if_pos hi0]
      have him0 : (p 1).im = 0 := le_antisymm hi hi0
      rcases ge_unit_circle_eq_one_or_neg_one hq him0 with h1 | h1
      · rw [h1] at hr; simp at hr; linarith
      · rw [if_neg (by rw [h1]; norm_num)]
        exact ge_q2_eq_q3 hp h1
    · rw [if_neg hi0, if_pos hr]
  · rintro ⟨hr, hi⟩
    unfold gaussE_phi
    by_cases hi0 : 0 ≤ (p 1).im
    · rw [if_pos hi0]
      have him0 : (p 1).im = 0 := le_antisymm hi hi0
      rcases ge_unit_circle_eq_one_or_neg_one hq him0 with h1 | h1
      · rw [if_pos (by rw [h1]; norm_num)]
        exact (ge_q4_eq_q1 hp h1).symm
      · rw [h1] at hr; simp at hr; linarith
    · rw [if_neg hi0]
      by_cases hr0 : (p 1).re ≤ 0
      · rw [if_pos hr0]
        have hre0 : (p 1).re = 0 := le_antisymm hr0 hr
        rcases ge_unit_circle_eq_I_or_neg_I hq hre0 with hI | hI
        · rw [hI] at hi; simp at hi; linarith
        · exact ge_q3_eq_q4 hp hI
      · rw [if_neg hr0]

theorem gaussE_phi_mapsTo : Set.MapsTo gaussE_phi segreT2 gaussE := by
  intro p hp
  have hu : ‖p 0‖ = 1 := hp 0
  have hq : ‖p 1‖ = 1 := hp 1
  have hquad := ge_phi_eq_on_quadrants hp
  by_cases hi : 0 ≤ (p 1).im
  · have him_le : (p 1).im ≤ 1 := by
      calc (p 1).im ≤ ‖p 1‖ := Complex.im_le_norm (p 1)
      _ = 1 := hq
    by_cases hr : 0 ≤ (p 1).re
    · rw [hquad.1 ⟨hr, hi⟩]
      set t : ℝ := (p 1).im
      set ρ : ℝ := (1 - t) * ge_e0⁻¹ + t * ge_e0
      have hρ1 : ge_e0⁻¹ ≤ ρ := by dsimp only [ρ]; nlinarith [ge_e0_inv_lt_one, ge_e0_gt_one]
      have hρ2 : ρ ≤ ge_e0 := by dsimp only [ρ]; nlinarith [ge_e0_inv_lt_one, ge_e0_gt_one]
      obtain ⟨_, _, _, _, hwR, _, hY2⟩ := ge_in_bounds hu hρ1 hρ2
      set w0 := (ge_r / 2 : ℂ) * ((((1 - t) * ge_e0⁻¹ + t * ge_e0 : ℝ) : ℂ) * p 0 +
          ((((1 - t) * ge_e0⁻¹ + t * ge_e0 : ℝ) : ℂ) * p 0)⁻¹)
      have hwne : w0 ≠ (ge_R : ℂ) := by
        intro h
        change ‖w0‖ < ge_R at hwR
        rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ge_R_pos] at hwR
        linarith
      exact ge_quarticToProj_mem hwne hY2
    · have hr' : (p 1).re ≤ 0 := le_of_not_ge hr
      rw [hquad.2.1 ⟨hr', hi⟩]
      set t : ℝ := -(p 1).re
      have ht0 : 0 ≤ t := by linarith
      have ht1 : t ≤ 1 := by
        have hre := Complex.re_le_norm (-(p 1))
        simp only [Complex.neg_re, norm_neg, hq] at hre
        linarith
      obtain ⟨_, _, _, _, _, hwR, _, _, _, hY2⟩ := ge_annulus_bounds hu ht0 ht1
      set w0 := (((1 - t) + t / Complex.normSq (ge_zbnd (p 0)) : ℝ) : ℂ) * ge_zbnd (p 0)
      have hwne : w0 ≠ (ge_R : ℂ) := by
        intro h
        change ‖w0‖ < ge_R at hwR
        rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ge_R_pos] at hwR
        linarith
      exact ge_quarticToProj_mem hwne hY2
  · have hi' : (p 1).im ≤ 0 := le_of_not_ge hi
    have ht1 : -(p 1).im ≤ 1 := by
      have : -((p 1).im) ≤ ‖p 1‖ := by simpa using Complex.im_le_norm (-(p 1))
      linarith
    by_cases hr : (p 1).re ≤ 0
    · rw [hquad.2.2.1 ⟨hr, hi'⟩]
      set t : ℝ := -(p 1).im
      set ρ' : ℝ := (1 - t) * ge_e0 + t * ge_e0⁻¹
      have hρ1 : ge_e0⁻¹ ≤ ρ' := by dsimp only [ρ']; nlinarith [ge_e0_inv_lt_one, ge_e0_gt_one]
      have hρ2 : ρ' ≤ ge_e0 := by dsimp only [ρ']; nlinarith [ge_e0_inv_lt_one, ge_e0_gt_one]
      have hus : ‖star (p 0)‖ = 1 := by simpa [norm_star] using hu
      obtain ⟨hz0, _, _, _, _, hre, _⟩ := ge_in_bounds hus hρ1 hρ2
      exact ge_outToProj_mem hz0 hre
    · have hr' : 0 ≤ (p 1).re := le_of_not_ge hr
      rw [hquad.2.2.2 ⟨hr', hi'⟩]
      set t : ℝ := 1 - (p 1).re
      have ht0 : 0 ≤ t := by
        have : (p 1).re ≤ ‖p 1‖ := Complex.re_le_norm (p 1)
        linarith
      have ht1' : t ≤ 1 := by linarith
      have hus : ‖star (p 0)‖ = 1 := by simpa [norm_star] using hu
      have hzb_star : ge_zbnd (star (p 0)) = star (ge_zbnd (p 0)) := ge_zbnd_star (p 0)
      have hns_star : Complex.normSq (star (ge_zbnd (p 0))) = Complex.normSq (ge_zbnd (p 0)) :=
        Complex.normSq_conj _
      have hw_eq : (((1 - t) + t / Complex.normSq (ge_zbnd (star (p 0))) : ℝ) : ℂ) *
          ge_zbnd (star (p 0)) =
          (((1 - (p 1).re) / Complex.normSq (ge_zbnd (p 0)) + (p 1).re : ℝ) : ℂ) *
          star (ge_zbnd (p 0)) := by
        rw [hzb_star, hns_star]
        congr 1
        dsimp only [t]
        push_cast
        ring
      obtain ⟨_, _, _, _, _, hwR, _, _, _, hY2⟩ := ge_annulus_bounds hus ht0 ht1'
      rw [hw_eq] at hwR hY2
      have hwne : (((1 - (p 1).re) / Complex.normSq (ge_zbnd (p 0)) + (p 1).re : ℝ) : ℂ) *
          star (ge_zbnd (p 0)) ≠ (ge_R : ℂ) := by
        intro h
        rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ge_R_pos] at hwR
        linarith
      exact ge_quarticToProj_mem hwne (by rw [neg_sq]; exact hY2)

/-! ### 6. Continuity of `gaussE_phi` on `segreT2` -/

private lemma ge_continuousOn_projPt {α : Type*} [TopologicalSpace α] {S : Set α}
    {v : α → Fin 3 → ℂ} (hv_cont : ContinuousOn v S) (hv_ne : ∀ a ∈ S, v a ≠ 0) :
    ContinuousOn (fun a => projPt (v a)) S := by
  refine continuousOn_pi.2 fun ij => ?_
  have hc : ∀ j : Fin 3, ContinuousOn (fun a => v a j) S := fun j =>
    (continuous_apply j).continuousOn.comp hv_cont (Set.mapsTo_univ _ _)
  have hnum : ContinuousOn (fun a => v a ij.1 * star (v a ij.2)) S :=
    (hc ij.1).mul (continuous_star.continuousOn.comp (hc ij.2) (Set.mapsTo_univ _ _))
  have hden : ContinuousOn (fun a => ∑ j : Fin 3, v a j * star (v a j)) S :=
    continuousOn_finsetSum Finset.univ fun j _ =>
      (hc j).mul (continuous_star.continuousOn.comp (hc j) (Set.mapsTo_univ _ _))
  refine hnum.div hden fun a ha h0 => ?_
  have htr := hTr_projPt (hv_ne a ha)
  simp only [hTr, projPt, h0, div_zero, Finset.sum_const_zero] at htr
  exact one_ne_zero htr.symm

theorem gaussE_isCompact_segreT2_aux : IsCompact segreT2 := by
  have heq : segreT2 = Set.pi Set.univ (fun _ : Fin 2 => Metric.sphere (0 : ℂ) 1) := by
    ext p
    simp [segreT2]
  rw [heq]
  exact isCompact_univ_pi fun _ => isCompact_sphere 0 1

theorem gaussE_phi_continuousOn : ContinuousOn gaussE_phi segreT2 := by
  let S1 : Set (Fin 2 → ℂ) := {p | 0 ≤ (p 1).re ∧ 0 ≤ (p 1).im}
  let S2 : Set (Fin 2 → ℂ) := {p | (p 1).re ≤ 0 ∧ 0 ≤ (p 1).im}
  let S3 : Set (Fin 2 → ℂ) := {p | (p 1).re ≤ 0 ∧ (p 1).im ≤ 0}
  let S4 : Set (Fin 2 → ℂ) := {p | 0 ≤ (p 1).re ∧ (p 1).im ≤ 0}
  have hc_re : Continuous (fun p : Fin 2 → ℂ => (p 1).re) :=
    Complex.continuous_re.comp (continuous_apply 1)
  have hc_im : Continuous (fun p : Fin 2 → ℂ => (p 1).im) :=
    Complex.continuous_im.comp (continuous_apply 1)
  have hS1 : IsClosed S1 := (isClosed_le continuous_const hc_re).inter (isClosed_le continuous_const hc_im)
  have hS2 : IsClosed S2 := (isClosed_le hc_re continuous_const).inter (isClosed_le continuous_const hc_im)
  have hS3 : IsClosed S3 := (isClosed_le hc_re continuous_const).inter (isClosed_le hc_im continuous_const)
  have hS4 : IsClosed S4 := (isClosed_le continuous_const hc_re).inter (isClosed_le hc_im continuous_const)
  have hcov : segreT2 = segreT2 ∩ ((S1 ∪ S2) ∪ (S3 ∪ S4)) := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_union, S1, S2, S3, S4, Set.mem_ofPred_eq]
    constructor
    · intro hp
      refine ⟨hp, ?_⟩
      rcases le_total 0 (p 1).im with hi | hi <;> rcases le_total 0 (p 1).re with hr | hr
      · left; left; exact ⟨hr, hi⟩
      · left; right; exact ⟨hr, hi⟩
      · right; right; exact ⟨hr, hi⟩
      · right; left; exact ⟨hr, hi⟩
    · exact fun h => h.1
  have hq1_cont : ContinuousOn ge_q1 (segreT2 ∩ S1) := by
    let v : (Fin 2 → ℂ) → Fin 3 → ℂ := fun p =>
      let ρ := (1 - (p 1).im) * ge_e0⁻¹ + (p 1).im * ge_e0
      let z := (ρ : ℂ) * p 0
      let w := (ge_r / 2 : ℂ) * (z + z⁻¹)
      let uv := (ge_r / 2 : ℂ) * (z - z⁻¹)
      let Y := uv * (Complex.I * ge_rhpSqrt ((ge_R : ℂ) ^ 2 - w ^ 2))
      ![((ge_R : ℂ) * w + 1) * (w - (ge_R : ℂ)), (Real.sqrt 2 : ℂ) * (ge_R : ℂ) * Y,
        (w - (ge_R : ℂ)) ^ 2]
    refine ge_continuousOn_projPt (v := v) ?_ ?_
    · have hρ : ContinuousOn (fun p : Fin 2 → ℂ =>
          (1 - (p 1).im) * ge_e0⁻¹ + (p 1).im * ge_e0) (segreT2 ∩ S1) :=
        Continuous.continuousOn (((continuous_const.sub hc_im).mul continuous_const).add
          (hc_im.mul continuous_const))
      have hz : ContinuousOn (fun p : Fin 2 → ℂ =>
          (((1 - (p 1).im) * ge_e0⁻¹ + (p 1).im * ge_e0 : ℝ) : ℂ) * p 0) (segreT2 ∩ S1) :=
        (Complex.continuous_ofReal.continuousOn.comp hρ (Set.mapsTo_univ _ _)).mul
          ((continuous_apply 0).continuousOn)
      have hz_ne : ∀ p ∈ segreT2 ∩ S1,
          (((1 - (p 1).im) * ge_e0⁻¹ + (p 1).im * ge_e0 : ℝ) : ℂ) * p 0 ≠ 0 := by
        rintro p ⟨hp, _, hi⟩
        have him : (p 1).im ≤ 1 := (Complex.im_le_norm (p 1)).trans (hp 1).le
        have hρ1 : ge_e0⁻¹ ≤ (1 - (p 1).im) * ge_e0⁻¹ + (p 1).im * ge_e0 := by
          nlinarith [ge_e0_inv_lt_one, ge_e0_gt_one]
        have hρ2 : (1 - (p 1).im) * ge_e0⁻¹ + (p 1).im * ge_e0 ≤ ge_e0 := by
          nlinarith [ge_e0_inv_lt_one, ge_e0_gt_one]
        exact (ge_in_bounds (hp 0) hρ1 hρ2).1
      have hw : ContinuousOn (fun p : Fin 2 → ℂ =>
          let z := (((1 - (p 1).im) * ge_e0⁻¹ + (p 1).im * ge_e0 : ℝ) : ℂ) * p 0
          (ge_r / 2 : ℂ) * (z + z⁻¹)) (segreT2 ∩ S1) :=
        continuousOn_const.mul (hz.add (hz.inv₀ hz_ne))
      have huv : ContinuousOn (fun p : Fin 2 → ℂ =>
          let z := (((1 - (p 1).im) * ge_e0⁻¹ + (p 1).im * ge_e0 : ℝ) : ℂ) * p 0
          (ge_r / 2 : ℂ) * (z - z⁻¹)) (segreT2 ∩ S1) :=
        continuousOn_const.mul (hz.sub (hz.inv₀ hz_ne))
      have harg : ContinuousOn (fun p : Fin 2 → ℂ =>
          let z := (((1 - (p 1).im) * ge_e0⁻¹ + (p 1).im * ge_e0 : ℝ) : ℂ) * p 0
          (ge_R : ℂ) ^ 2 - ((ge_r / 2 : ℂ) * (z + z⁻¹)) ^ 2) (segreT2 ∩ S1) :=
        continuousOn_const.sub (hw.pow 2)
      have hre : Set.MapsTo (fun p : Fin 2 → ℂ =>
          let z := (((1 - (p 1).im) * ge_e0⁻¹ + (p 1).im * ge_e0 : ℝ) : ℂ) * p 0
          (ge_R : ℂ) ^ 2 - ((ge_r / 2 : ℂ) * (z + z⁻¹)) ^ 2) (segreT2 ∩ S1) {ζ : ℂ | 0 < ζ.re} := by
        rintro p ⟨hp, _, hi⟩
        have him : (p 1).im ≤ 1 := (Complex.im_le_norm (p 1)).trans (hp 1).le
        have hρ1 : ge_e0⁻¹ ≤ (1 - (p 1).im) * ge_e0⁻¹ + (p 1).im * ge_e0 := by
          nlinarith [ge_e0_inv_lt_one, ge_e0_gt_one]
        have hρ2 : (1 - (p 1).im) * ge_e0⁻¹ + (p 1).im * ge_e0 ≤ ge_e0 := by
          nlinarith [ge_e0_inv_lt_one, ge_e0_gt_one]
        exact (ge_in_bounds (hp 0) hρ1 hρ2).2.2.2.2.2.1
      have hY : ContinuousOn (fun p : Fin 2 → ℂ => (v p) 1) (segreT2 ∩ S1) :=
        continuousOn_const.mul (huv.mul (continuousOn_const.mul (ge_rhpSqrt_continuousOn.comp harg hre)))
      refine continuousOn_pi.2 fun i => ?_
      fin_cases i
      · exact ((continuousOn_const.mul hw).add continuousOn_const).mul (hw.sub continuousOn_const)
      · exact hY
      · exact (hw.sub continuousOn_const).pow 2
    · rintro p ⟨hp, _, hi⟩ hv0
      have him : (p 1).im ≤ 1 := (Complex.im_le_norm (p 1)).trans (hp 1).le
      have hρ1 : ge_e0⁻¹ ≤ (1 - (p 1).im) * ge_e0⁻¹ + (p 1).im * ge_e0 := by
        nlinarith [ge_e0_inv_lt_one, ge_e0_gt_one]
      have hρ2 : (1 - (p 1).im) * ge_e0⁻¹ + (p 1).im * ge_e0 ≤ ge_e0 := by
        nlinarith [ge_e0_inv_lt_one, ge_e0_gt_one]
      have hwR := (ge_in_bounds (hp 0) hρ1 hρ2).2.2.2.2.1
      have h2 := congrFun hv0 2
      have hsub := eq_zero_of_pow_eq_zero h2
      have heq : (ge_r / 2 : ℂ) * ((((1 - (p 1).im) * ge_e0⁻¹ + (p 1).im * ge_e0 : ℝ) : ℂ) * p 0 +
          ((((1 - (p 1).im) * ge_e0⁻¹ + (p 1).im * ge_e0 : ℝ) : ℂ) * p 0)⁻¹) = (ge_R : ℂ) :=
        sub_eq_zero.1 hsub
      rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ge_R_pos] at hwR
      linarith
  have hq2_cont : ContinuousOn ge_q2 (segreT2 ∩ S2) := by
    let z0f : (Fin 2 → ℂ) → ℂ := fun p => ge_zbnd (p 0)
    have hz0_cont : Continuous z0f := by
      unfold z0f ge_zbnd
      exact continuous_const.mul ((continuous_const.mul (continuous_apply 0)).add
        (continuous_const.mul (continuous_star.comp (continuous_apply 0))))
    let wf : (Fin 2 → ℂ) → ℂ := fun p =>
      (((1 - (-(p 1).re)) + (-(p 1).re) / Complex.normSq (z0f p) : ℝ) : ℂ) * z0f p
    have hw_cont : ContinuousOn wf (segreT2 ∩ S2) := by
      have hns : ContinuousOn (fun p => Complex.normSq (z0f p)) (segreT2 ∩ S2) :=
        (Complex.continuous_normSq.comp hz0_cont).continuousOn
      have hlam : ContinuousOn (fun p : Fin 2 → ℂ =>
          (1 - (-(p 1).re)) + (-(p 1).re) / Complex.normSq (z0f p)) (segreT2 ∩ S2) :=
        (continuous_const.sub hc_re.neg).continuousOn.add
          (hc_re.neg.continuousOn.div hns fun p ⟨hp, _⟩ =>
            (Complex.normSq_pos.2 (ge_zbnd_ne_zero (hp 0))).ne')
      exact (Complex.continuous_ofReal.continuousOn.comp hlam (Set.mapsTo_univ _ _)).mul hz0_cont.continuousOn
    have hbounds : ∀ p ∈ segreT2 ∩ S2,
        wf p ≠ 0 ∧ wf p ≠ (ge_R : ℂ) ∧
        0 < (1 - (ge_r : ℂ) ^ 2 / (wf p) ^ 2).re ∧
        0 < (1 - (wf p) ^ 2 / (ge_R : ℂ) ^ 2).re := by
      rintro p ⟨hp, hr, _⟩
      have ht0 : 0 ≤ -(p 1).re := by linarith
      have ht1 : -(p 1).re ≤ 1 := by
        have := Complex.re_le_norm (-(p 1))
        simp only [Complex.neg_re, norm_neg, hp 1] at this
        exact this
      obtain ⟨_, _, _, _, _, hwR, hw0, hre1, hre2, _⟩ := ge_annulus_bounds (hp 0) ht0 ht1
      refine ⟨hw0, fun h => ?_, hre1, hre2⟩
      change ‖wf p‖ < ge_R at hwR
      rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ge_R_pos] at hwR
      linarith
    have hY_cont : ContinuousOn (fun p => ge_annulusY (wf p)) (segreT2 ∩ S2) := by
      have ha1 : ContinuousOn (fun p => 1 - (ge_r : ℂ) ^ 2 / (wf p) ^ 2) (segreT2 ∩ S2) :=
        continuousOn_const.sub (continuousOn_const.div (hw_cont.pow 2) fun p hp =>
          pow_ne_zero 2 (hbounds p hp).1)
      have ha2 : ContinuousOn (fun p => 1 - (wf p) ^ 2 / (ge_R : ℂ) ^ 2) (segreT2 ∩ S2) :=
        continuousOn_const.sub ((hw_cont.pow 2).div_const _)
      have hs1 := ge_rhpSqrt_continuousOn.comp ha1 (fun p hp => (hbounds p hp).2.2.1)
      have hs2 := ge_rhpSqrt_continuousOn.comp ha2 (fun p hp => (hbounds p hp).2.2.2)
      exact (((continuousOn_const.mul hw_cont).mul hs1).mul hs2)
    refine ge_continuousOn_projPt (v := fun p => ![((ge_R : ℂ) * wf p + 1) * (wf p - (ge_R : ℂ)),
        (Real.sqrt 2 : ℂ) * (ge_R : ℂ) * ge_annulusY (wf p), (wf p - (ge_R : ℂ)) ^ 2]) ?_ ?_
    · refine continuousOn_pi.2 fun i => ?_
      fin_cases i
      · exact ((continuousOn_const.mul hw_cont).add continuousOn_const).mul
          (hw_cont.sub continuousOn_const)
      · exact continuousOn_const.mul hY_cont
      · exact (hw_cont.sub continuousOn_const).pow 2
    · intro p hp hv0
      exact pow_ne_zero 2 (sub_ne_zero.2 (hbounds p hp).2.1) (congrFun hv0 2)
  have hq3_cont : ContinuousOn ge_q3 (segreT2 ∩ S3) := by
    let z'f : (Fin 2 → ℂ) → ℂ := fun p =>
      (((1 - (-(p 1).im)) * ge_e0 + (-(p 1).im) * ge_e0⁻¹ : ℝ) : ℂ) * star (p 0)
    have hz' : ContinuousOn z'f (segreT2 ∩ S3) := by
      have hρ : ContinuousOn (fun p : Fin 2 → ℂ =>
          (1 - (-(p 1).im)) * ge_e0 + (-(p 1).im) * ge_e0⁻¹) (segreT2 ∩ S3) :=
        Continuous.continuousOn (((continuous_const.sub hc_im.neg).mul continuous_const).add
          (hc_im.neg.mul continuous_const))
      exact (Complex.continuous_ofReal.continuousOn.comp hρ (Set.mapsTo_univ _ _)).mul
        (continuous_star.comp (continuous_apply 0)).continuousOn
    have hz'_bnds : ∀ p ∈ segreT2 ∩ S3,
        z'f p ≠ 0 ∧ 0 < ((ge_R : ℂ) ^ 2 - ((ge_r / 2 : ℂ) * (z'f p + (z'f p)⁻¹)) ^ 2).re := by
      rintro p ⟨hp, _, hi⟩
      have ht0 : 0 ≤ -(p 1).im := by linarith
      have ht1 : -(p 1).im ≤ 1 := by
        have := Complex.im_le_norm (-(p 1))
        simp only [Complex.neg_im, norm_neg, hp 1] at this
        exact this
      have hρ1 : ge_e0⁻¹ ≤ (1 - (-(p 1).im)) * ge_e0 + (-(p 1).im) * ge_e0⁻¹ := by
        nlinarith [ge_e0_inv_lt_one, ge_e0_gt_one]
      have hρ2 : (1 - (-(p 1).im)) * ge_e0 + (-(p 1).im) * ge_e0⁻¹ ≤ ge_e0 := by
        nlinarith [ge_e0_inv_lt_one, ge_e0_gt_one]
      have hus : ‖star (p 0)‖ = 1 := by simpa [norm_star] using hp 0
      obtain ⟨hz0, _, _, _, _, hre, _⟩ := ge_in_bounds hus hρ1 hρ2
      exact ⟨hz0, hre⟩
    have hw' : ContinuousOn (fun p => (ge_r / 2 : ℂ) * (z'f p + (z'f p)⁻¹)) (segreT2 ∩ S3) :=
      continuousOn_const.mul (hz'.add (hz'.inv₀ fun p hp => (hz'_bnds p hp).1))
    have hS : ContinuousOn (fun p =>
        ge_rhpSqrt ((ge_R : ℂ) ^ 2 - ((ge_r / 2 : ℂ) * (z'f p + (z'f p)⁻¹)) ^ 2)) (segreT2 ∩ S3) :=
      ge_rhpSqrt_continuousOn.comp (continuousOn_const.sub (hw'.pow 2)) fun p hp => (hz'_bnds p hp).2
    let v3 : (Fin 2 → ℂ) → Fin 3 → ℂ := fun p =>
      let w' := (ge_r / 2 : ℂ) * (z'f p + (z'f p)⁻¹)
      ![-2 * ((ge_R : ℂ) + w') * z'f p * (z'f p - 1),
        2 * (Real.sqrt 2 : ℂ) * Complex.I * z'f p * (z'f p + 1) * ge_rhpSqrt ((ge_R : ℂ) ^ 2 - w' ^ 2),
        (z'f p - 1) ^ 3]
    refine ge_continuousOn_projPt (v := v3) ?_ ?_
    · refine continuousOn_pi.2 fun i => ?_
      fin_cases i
      · exact (((continuousOn_const.mul (continuousOn_const.add hw')).mul hz')).mul
          (hz'.sub continuousOn_const)
      · exact ((((continuousOn_const.mul hz').mul (hz'.add continuousOn_const))).mul hS)
      · exact (hz'.sub continuousOn_const).pow 3
    · intro p hp hv0
      by_cases hz1 : z'f p = 1
      · have h1 : v3 p 1 = 0 := congrFun hv0 1
        have hS0 : ge_rhpSqrt ((ge_R : ℂ) ^ 2 - ((ge_r / 2 : ℂ) * (z'f p + (z'f p)⁻¹)) ^ 2) ≠ 0 := by
          intro hs0
          have hre0 := congrArg Complex.re hs0
          rw [Complex.zero_re] at hre0
          linarith [ge_rhpSqrt_re_pos (hz'_bnds p hp).2]
        dsimp only [v3, Matrix.cons_val_one] at h1
        have hsne : (Real.sqrt 2 : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
        rw [hz1] at h1 hS0
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hsne)
          Complex.I_ne_zero) one_ne_zero) (by norm_num)) hS0 h1
      · exact pow_ne_zero 3 (sub_ne_zero.2 hz1) (congrFun hv0 2)
  have hq4_cont : ContinuousOn ge_q4 (segreT2 ∩ S4) := by
    let z0f : (Fin 2 → ℂ) → ℂ := fun p => ge_zbnd (p 0)
    have hz0_cont : Continuous z0f := by
      unfold z0f ge_zbnd
      exact continuous_const.mul ((continuous_const.mul (continuous_apply 0)).add
        (continuous_const.mul (continuous_star.comp (continuous_apply 0))))
    let wf : (Fin 2 → ℂ) → ℂ := fun p =>
      (((1 - (p 1).re) / Complex.normSq (z0f p) + (p 1).re : ℝ) : ℂ) * star (z0f p)
    have hw_cont : ContinuousOn wf (segreT2 ∩ S4) := by
      have hns : ContinuousOn (fun p => Complex.normSq (z0f p)) (segreT2 ∩ S4) :=
        (Complex.continuous_normSq.comp hz0_cont).continuousOn
      have hlam : ContinuousOn (fun p : Fin 2 → ℂ =>
          (1 - (p 1).re) / Complex.normSq (z0f p) + (p 1).re) (segreT2 ∩ S4) :=
        ((continuous_const.sub hc_re).continuousOn.div hns fun p ⟨hp, _⟩ =>
          (Complex.normSq_pos.2 (ge_zbnd_ne_zero (hp 0))).ne').add hc_re.continuousOn
      exact (Complex.continuous_ofReal.continuousOn.comp hlam (Set.mapsTo_univ _ _)).mul
        (continuous_star.comp hz0_cont).continuousOn
    have hbounds : ∀ p ∈ segreT2 ∩ S4,
        wf p ≠ 0 ∧ wf p ≠ (ge_R : ℂ) ∧
        0 < (1 - (ge_r : ℂ) ^ 2 / (wf p) ^ 2).re ∧
        0 < (1 - (wf p) ^ 2 / (ge_R : ℂ) ^ 2).re := by
      rintro p ⟨hp, hr, _⟩
      have ht0 : 0 ≤ 1 - (p 1).re := by
        have : (p 1).re ≤ ‖p 1‖ := Complex.re_le_norm (p 1)
        linarith [hp 1]
      have ht1 : 1 - (p 1).re ≤ 1 := by linarith
      have hus : ‖star (p 0)‖ = 1 := by simpa [norm_star] using hp 0
      have hzb_star : ge_zbnd (star (p 0)) = star (ge_zbnd (p 0)) := ge_zbnd_star (p 0)
      have hns_star : Complex.normSq (star (ge_zbnd (p 0))) = Complex.normSq (ge_zbnd (p 0)) :=
        Complex.normSq_conj _
      have hw_eq : wf p = (((1 - (1 - (p 1).re)) + (1 - (p 1).re) /
          Complex.normSq (ge_zbnd (star (p 0))) : ℝ) : ℂ) * ge_zbnd (star (p 0)) := by
        dsimp only [wf, z0f]
        rw [hzb_star, hns_star]
        congr 1; push_cast; ring
      obtain ⟨_, _, _, _, _, hwR, hw0, hre1, hre2, _⟩ := ge_annulus_bounds hus ht0 ht1
      rw [← hw_eq] at hwR hw0 hre1 hre2
      refine ⟨hw0, fun h => ?_, hre1, hre2⟩
      rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ge_R_pos] at hwR
      linarith
    have hY_cont : ContinuousOn (fun p => -ge_annulusY (wf p)) (segreT2 ∩ S4) := by
      have ha1 : ContinuousOn (fun p => 1 - (ge_r : ℂ) ^ 2 / (wf p) ^ 2) (segreT2 ∩ S4) :=
        continuousOn_const.sub (continuousOn_const.div (hw_cont.pow 2) fun p hp =>
          pow_ne_zero 2 (hbounds p hp).1)
      have ha2 : ContinuousOn (fun p => 1 - (wf p) ^ 2 / (ge_R : ℂ) ^ 2) (segreT2 ∩ S4) :=
        continuousOn_const.sub ((hw_cont.pow 2).div_const _)
      have hs1 := ge_rhpSqrt_continuousOn.comp ha1 (fun p hp => (hbounds p hp).2.2.1)
      have hs2 := ge_rhpSqrt_continuousOn.comp ha2 (fun p hp => (hbounds p hp).2.2.2)
      exact (((continuousOn_const.mul hw_cont).mul hs1).mul hs2).neg
    refine ge_continuousOn_projPt (v := fun p => ![((ge_R : ℂ) * wf p + 1) * (wf p - (ge_R : ℂ)),
        (Real.sqrt 2 : ℂ) * (ge_R : ℂ) * (-ge_annulusY (wf p)), (wf p - (ge_R : ℂ)) ^ 2]) ?_ ?_
    · refine continuousOn_pi.2 fun i => ?_
      fin_cases i
      · exact ((continuousOn_const.mul hw_cont).add continuousOn_const).mul
          (hw_cont.sub continuousOn_const)
      · exact continuousOn_const.mul hY_cont
      · exact (hw_cont.sub continuousOn_const).pow 2
    · intro p hp hv0
      exact pow_ne_zero 2 (sub_ne_zero.2 (hbounds p hp).2.1) (congrFun hv0 2)
  have hp1 : ContinuousOn gaussE_phi (segreT2 ∩ S1) :=
    hq1_cont.congr fun p ⟨hp, hpS⟩ => (ge_phi_eq_on_quadrants hp).1 hpS
  have hp2 : ContinuousOn gaussE_phi (segreT2 ∩ S2) :=
    hq2_cont.congr fun p ⟨hp, hpS⟩ => (ge_phi_eq_on_quadrants hp).2.1 hpS
  have hp3 : ContinuousOn gaussE_phi (segreT2 ∩ S3) :=
    hq3_cont.congr fun p ⟨hp, hpS⟩ => (ge_phi_eq_on_quadrants hp).2.2.1 hpS
  have hp4 : ContinuousOn gaussE_phi (segreT2 ∩ S4) :=
    hq4_cont.congr fun p ⟨hp, hpS⟩ => (ge_phi_eq_on_quadrants hp).2.2.2 hpS
  have hT2c : IsClosed segreT2 := gaussE_isCompact_segreT2_aux.isClosed
  rw [hcov]
  simp only [Set.inter_union_distrib_left]
  exact ((hp1.union_of_isClosed hp2 (hT2c.inter hS1) (hT2c.inter hS2)).union_of_isClosed
    (hp3.union_of_isClosed hp4 (hT2c.inter hS3) (hT2c.inter hS4))
    ((hT2c.inter hS1).union (hT2c.inter hS2))
    ((hT2c.inter hS3).union (hT2c.inter hS4)))

/-! ### 7. Closed-form inverse `gaussE_psi : gaussE → segreT2` and homeomorphism -/

noncomputable def ge_tInf : ℝ := (ge_e0 - 1) / (ge_e0 - ge_e0⁻¹)
noncomputable def ge_qInf : ℂ := ⟨-Real.sqrt (1 - ge_tInf ^ 2), -ge_tInf⟩

noncomputable def ge_psiIn (w Y : ℂ) : Fin 2 → ℂ :=
  let uv := Y / (Complex.I * ge_rhpSqrt ((ge_R : ℂ) ^ 2 - w ^ 2))
  let z := (w + uv) / (ge_r : ℂ)
  let u := (((‖z‖⁻¹ : ℝ) : ℂ) * z)
  let t := (‖z‖ - ge_e0⁻¹) / (ge_e0 - ge_e0⁻¹)
  ![u, ⟨Real.sqrt (1 - t ^ 2), t⟩]

noncomputable def ge_psiOut (w' Y' : ℂ) : Fin 2 → ℂ :=
  let uv' := Y' / (Complex.I * ge_rhpSqrt ((ge_R : ℂ) ^ 2 - w' ^ 2))
  let z' := (w' + uv') / (ge_r : ℂ)
  let u := star ((((‖z'‖⁻¹ : ℝ) : ℂ) * z'))
  let t := (ge_e0 - ‖z'‖) / (ge_e0 - ge_e0⁻¹)
  ![u, ⟨-Real.sqrt (1 - t ^ 2), -t⟩]

noncomputable def ge_psiAnn (w Y : ℂ) : Fin 2 → ℂ :=
  let lam := Real.sqrt (ge_Q w)
  let z0 := (((lam⁻¹ : ℝ) : ℂ) * w)
  let tpos := (lam - 1) / ((Complex.normSq z0)⁻¹ - 1)
  let sgn := (Y / ge_annulusY w).re
  if 0 ≤ sgn then
    ![⟨z0.re / ge_ellA, z0.im / ge_ellB⟩, ⟨-tpos, Real.sqrt (1 - tpos ^ 2)⟩]
  else
    let t := 1 - tpos
    ![⟨z0.re / ge_ellA, -z0.im / ge_ellB⟩, ⟨t, -Real.sqrt (1 - t ^ 2)⟩]

noncomputable def gaussE_psi (P : HSpace 2) : Fin 2 → ℂ := by
  classical
  exact if P (2, 2) = 0 then ![1, ge_qInf]
  else
    let x : ℂ := P (0, 2) / P (2, 2)
    let y : ℂ := P (1, 2) / P (2, 2)
    let w : ℂ := ((ge_R : ℂ) * x + 1) / (x - (ge_R : ℂ))
    let Y : ℂ := 4 * (Real.sqrt 2 : ℂ) * (ge_R : ℂ) * y / (x - (ge_R : ℂ)) ^ 2
    if x ≠ (ge_R : ℂ) ∧ ge_Q w ≤ 1 then ge_psiIn w Y
    else
      let w' : ℂ := (x - (ge_R : ℂ)) / ((ge_R : ℂ) * x + 1)
      let Y' : ℂ := 4 * (Real.sqrt 2 : ℂ) * (ge_R : ℂ) * y / ((ge_R : ℂ) * x + 1) ^ 2
      if (ge_R : ℂ) * x + 1 ≠ 0 ∧ ge_Q w' ≤ 1 then ge_psiOut w' Y'
      else ge_psiAnn w Y

private lemma ge_xy_eq_and_cubic {P : HSpace 2} (hP : P ∈ gaussE) (hp22 : P (2, 2) ≠ 0) :
    let x : ℂ := P (0, 2) / P (2, 2)
    let y : ℂ := P (1, 2) / P (2, 2)
    P = projPt ![x, y, 1] ∧ y ^ 2 = x ^ 3 - x := by
  obtain ⟨z, hz0, hPz, hcub⟩ := hP
  have hz2 : z 2 ≠ 0 := by
    intro hz20
    apply hp22
    rw [← hPz]
    simp [projPt, hz20]
  obtain ⟨_, hx, hy, hproj⟩ := ge_projPt_coords_of_z2_ne_zero hz2
  rw [hPz] at hx hy hproj
  rw [← hx, ← hy] at hproj
  refine ⟨hproj, ?_⟩
  rw [hx, hy]
  field_simp [hz2]
  linear_combination hcub

private lemma ge_P_eq_inf_of_z2_zero {P : HSpace 2} (hP : P ∈ gaussE) (hp22 : P (2, 2) = 0) :
    P = projPt ![0, 1, 0] := by
  obtain ⟨z, hz0, hPz, hcub⟩ := hP
  have hz2 : z 2 = 0 := by
    by_contra hne
    have hp0 : projPt z (2, 2) ≠ 0 := (ge_projPt_coords_of_z2_ne_zero hne).1
    rw [hPz] at hp0
    exact hp0 hp22
  rw [hz2] at hcub
  simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at hcub
  have hz0_zero : z 0 = 0 := eq_zero_of_pow_eq_zero hcub.symm
  have hz1 : z 1 ≠ 0 := by
    intro h1
    apply hz0
    funext i
    fin_cases i <;> simp [hz0_zero, h1, hz2]
  rw [← hPz, ← ret_projPt_smul (inv_ne_zero hz1)]
  congr 1
  funext i
  fin_cases i <;> simp [hz0_zero, hz2, inv_mul_cancel₀ hz1]

private lemma ge_quartic_eq_of_cubic {x y : ℂ} (hcub : y ^ 2 = x ^ 3 - x)
    (hx : x ≠ (ge_R : ℂ)) :
    let w : ℂ := ((ge_R : ℂ) * x + 1) / (x - (ge_R : ℂ))
    let Y : ℂ := 4 * (Real.sqrt 2 : ℂ) * (ge_R : ℂ) * y / (x - (ge_R : ℂ)) ^ 2
    Y ^ 2 = (w ^ 2 - (ge_r : ℂ) ^ 2) * (w ^ 2 - (ge_R : ℂ) ^ 2) := by
  intro w Y
  have hden : x - (ge_R : ℂ) ≠ 0 := sub_ne_zero.2 hx
  have hrR : (ge_r : ℂ) * (ge_R : ℂ) = 1 := ge_r_mul_R_c
  have hRsub_r : (ge_R : ℂ) - (ge_r : ℂ) = 2 := by
    have : ge_R - ge_r = 2 := by unfold ge_R ge_r; ring
    exact_mod_cast this
  have hRadd_r : (ge_R : ℂ) + (ge_r : ℂ) = 2 * (Real.sqrt 2 : ℂ) := by
    have : ge_R + ge_r = 2 * Real.sqrt 2 := by unfold ge_R ge_r; ring
    exact_mod_cast this
  have hR1 : (ge_R : ℂ) ^ 2 + 1 = 2 * (Real.sqrt 2 : ℂ) * (ge_R : ℂ) := ge_R_sq_add_one_c
  have h1subR : 1 - (ge_R : ℂ) ^ 2 = -2 * (ge_R : ℂ) := by
    have : 1 - ge_R ^ 2 = -2 * ge_R := by
      unfold ge_R; have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num); nlinarith
    exact_mod_cast this
  have hs2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := ge_sqrt2_sq_c
  have f1 : w - (ge_r : ℂ) = 2 * (x + 1) / (x - (ge_R : ℂ)) := by
    dsimp only [w]; field_simp [hden]
    linear_combination x * hRsub_r + hrR
  have f2 : w + (ge_r : ℂ) = 2 * (Real.sqrt 2 : ℂ) * x / (x - (ge_R : ℂ)) := by
    dsimp only [w]; field_simp [hden]
    linear_combination x * hRadd_r - hrR
  have f3 : w - (ge_R : ℂ) = 2 * (Real.sqrt 2 : ℂ) * (ge_R : ℂ) / (x - (ge_R : ℂ)) := by
    dsimp only [w]; field_simp [hden]
    linear_combination hR1
  have f4 : w + (ge_R : ℂ) = 2 * (ge_R : ℂ) * (x - 1) / (x - (ge_R : ℂ)) := by
    dsimp only [w]; field_simp [hden]
    linear_combination h1subR
  calc
    Y ^ 2 = 16 * (Real.sqrt 2 : ℂ) ^ 2 * (ge_R : ℂ) ^ 2 * y ^ 2 / (x - (ge_R : ℂ)) ^ 4 := by
          dsimp only [Y]; rw [div_pow]; ring
    _ = 32 * (ge_R : ℂ) ^ 2 * (x ^ 3 - x) / (x - (ge_R : ℂ)) ^ 4 := by rw [hs2, hcub]; ring
    _ = ((2 * (x + 1)) * (2 * (Real.sqrt 2 : ℂ) * x) * (2 * (Real.sqrt 2 : ℂ) * (ge_R : ℂ)) *
          (2 * (ge_R : ℂ) * (x - 1))) / (x - (ge_R : ℂ)) ^ 4 := by
          have : 32 * (ge_R : ℂ) ^ 2 * (x ^ 3 - x) =
              ((2 * (x + 1)) * (2 * (Real.sqrt 2 : ℂ) * x) * (2 * (Real.sqrt 2 : ℂ) * (ge_R : ℂ)) *
              (2 * (ge_R : ℂ) * (x - 1))) := by
            calc
              32 * (ge_R : ℂ) ^ 2 * (x ^ 3 - x) = 16 * 2 * (ge_R : ℂ) ^ 2 * (x ^ 3 - x) := by ring
              _ = 16 * (Real.sqrt 2 : ℂ) ^ 2 * (ge_R : ℂ) ^ 2 * (x ^ 3 - x) := by rw [hs2]
              _ = _ := by ring
          rw [this]
    _ = (w - (ge_r : ℂ)) * (w + (ge_r : ℂ)) * ((w - (ge_R : ℂ)) * (w + (ge_R : ℂ))) := by
          rw [f1, f2, f3, f4]; field_simp [hden]
    _ = (w ^ 2 - (ge_r : ℂ) ^ 2) * (w ^ 2 - (ge_R : ℂ) ^ 2) := by ring

private lemma ge_quartic_inv_eq_of_cubic {x y : ℂ} (hcub : y ^ 2 = x ^ 3 - x)
    (hx : (ge_R : ℂ) * x + 1 ≠ 0) :
    let w' : ℂ := (x - (ge_R : ℂ)) / ((ge_R : ℂ) * x + 1)
    let Y' : ℂ := 4 * (Real.sqrt 2 : ℂ) * (ge_R : ℂ) * y / ((ge_R : ℂ) * x + 1) ^ 2
    Y' ^ 2 = (w' ^ 2 - (ge_r : ℂ) ^ 2) * (w' ^ 2 - (ge_R : ℂ) ^ 2) := by
  intro w' Y'
  have hrR : (ge_r : ℂ) * (ge_R : ℂ) = 1 := ge_r_mul_R_c
  have hs2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := ge_sqrt2_sq_c
  have hR1 : (ge_R : ℂ) ^ 2 + 1 = 2 * (Real.sqrt 2 : ℂ) * (ge_R : ℂ) := ge_R_sq_add_one_c
  by_cases hxR : x = (ge_R : ℂ)
  · subst hxR
    have hw'0 : w' = 0 := by simp [w']
    have hy2 : y ^ 2 = 2 * (ge_R : ℂ) ^ 2 := by
      have h1 : ((ge_R : ℂ) ^ 2 - 1) = 2 * (ge_R : ℂ) := by
        have : ge_R ^ 2 - 1 = 2 * ge_R := by
          unfold ge_R; have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num); nlinarith
        exact_mod_cast this
      calc
        y ^ 2 = (ge_R : ℂ) ^ 3 - (ge_R : ℂ) := hcub
        _ = (ge_R : ℂ) * ((ge_R : ℂ) ^ 2 - 1) := by ring
        _ = (ge_R : ℂ) * (2 * (ge_R : ℂ)) := by rw [h1]
        _ = 2 * (ge_R : ℂ) ^ 2 := by ring
    rw [hw'0]
    dsimp only [Y']
    rw [← sq, hR1]
    have hRne : (ge_R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ge_R_pos.ne'
    have hsne : (Real.sqrt 2 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
    calc
      (4 * (Real.sqrt 2 : ℂ) * (ge_R : ℂ) * y / (2 * (Real.sqrt 2 : ℂ) * (ge_R : ℂ)) ^ 2) ^ 2
          = 16 * (Real.sqrt 2 : ℂ) ^ 2 * (ge_R : ℂ) ^ 2 * y ^ 2 /
              (16 * (Real.sqrt 2 : ℂ) ^ 4 * (ge_R : ℂ) ^ 4) := by ring
      _ = 16 * 2 * (ge_R : ℂ) ^ 2 * (2 * (ge_R : ℂ) ^ 2) / (16 * (2 ^ 2) * (ge_R : ℂ) ^ 4) := by
            rw [show (Real.sqrt 2 : ℂ) ^ 4 = ((Real.sqrt 2 : ℂ) ^ 2) ^ 2 by ring, hs2, hy2]
      _ = 1 := by field_simp [hRne]
      _ = ((0 : ℂ) ^ 2 - (ge_r : ℂ) ^ 2) * ((0 : ℂ) ^ 2 - (ge_R : ℂ) ^ 2) := by
            calc
              1 = ((ge_r : ℂ) * (ge_R : ℂ)) ^ 2 := by rw [hrR, one_pow]
              _ = ((0 : ℂ) ^ 2 - (ge_r : ℂ) ^ 2) * ((0 : ℂ) ^ 2 - (ge_R : ℂ) ^ 2) := by ring
  · set w : ℂ := ((ge_R : ℂ) * x + 1) / (x - (ge_R : ℂ))
    set Y : ℂ := 4 * (Real.sqrt 2 : ℂ) * (ge_R : ℂ) * y / (x - (ge_R : ℂ)) ^ 2
    have hw_ne : w ≠ 0 := div_ne_zero hx (sub_ne_zero.2 hxR)
    have hw2_ne : w ^ 2 ≠ 0 := pow_ne_zero 2 hw_ne
    have hw'eq : w' = w⁻¹ := by dsimp only [w', w]; rw [inv_div]
    have hY'eq : Y' = Y / w ^ 2 := by
      dsimp only [Y', Y, w]
      field_simp [hx, sub_ne_zero.2 hxR]
    have hY2 := ge_quartic_eq_of_cubic hcub hxR
    have hden : (ge_r : ℂ) ^ 2 * (ge_R : ℂ) ^ 2 = 1 := by
      rw [← mul_pow, hrR, one_pow]
    have hY2' : Y ^ 2 = (w ^ 2 - (ge_r : ℂ) ^ 2) * (w ^ 2 - (ge_R : ℂ) ^ 2) := hY2
    rw [hw'eq, hY'eq]
    clear_value w Y
    rw [div_pow, hY2', inv_pow]
    field_simp
    linear_combination (1 - w ^ 4) * hden

private lemma ge_circle_pair_mem {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖(⟨Real.sqrt (1 - t ^ 2), t⟩ : ℂ)‖ = 1 ∧ ‖(⟨-Real.sqrt (1 - t ^ 2), -t⟩ : ℂ)‖ = 1 := by
  have hnn : 0 ≤ 1 - t ^ 2 := by nlinarith
  have h1 : Complex.normSq (⟨Real.sqrt (1 - t ^ 2), t⟩ : ℂ) = 1 := by
    have hsq := Real.mul_self_sqrt hnn
    simp only [Complex.normSq_apply]
    linarith
  have h2 : Complex.normSq (⟨-Real.sqrt (1 - t ^ 2), -t⟩ : ℂ) = 1 := by
    have hsq := Real.mul_self_sqrt hnn
    simp only [Complex.normSq_apply]
    linarith
  constructor
  · have := Complex.normSq_eq_norm_sq (⟨Real.sqrt (1 - t ^ 2), t⟩ : ℂ)
    rw [h1] at this; nlinarith [norm_nonneg (⟨Real.sqrt (1 - t ^ 2), t⟩ : ℂ)]
  · have := Complex.normSq_eq_norm_sq (⟨-Real.sqrt (1 - t ^ 2), -t⟩ : ℂ)
    rw [h2] at this; nlinarith [norm_nonneg (⟨-Real.sqrt (1 - t ^ 2), -t⟩ : ℂ)]

private lemma ge_in_coords_recover {w Y : ℂ} (hQw : ge_Q w ≤ 1)
    (hY2 : Y ^ 2 = (w ^ 2 - (ge_r : ℂ) ^ 2) * (w ^ 2 - (ge_R : ℂ) ^ 2)) :
    let S := ge_rhpSqrt ((ge_R : ℂ) ^ 2 - w ^ 2)
    let uv := Y / (Complex.I * S)
    let z := (w + uv) / (ge_r : ℂ)
    let ρ := ‖z‖
    let u := (((ρ⁻¹ : ℝ) : ℂ) * z)
    0 < ((ge_R : ℂ) ^ 2 - w ^ 2).re ∧ S ≠ 0 ∧ uv * (Complex.I * S) = Y ∧
      z ≠ 0 ∧ ‖u‖ = 1 ∧ z = (ρ : ℂ) * u ∧ ge_e0⁻¹ ≤ ρ ∧ ρ ≤ ge_e0 ∧
      w = (ge_r / 2 : ℂ) * (z + z⁻¹) ∧ uv = (ge_r / 2 : ℂ) * (z - z⁻¹) := by
  intro S uv z ρ u
  have hnw : ‖w‖ ≤ 3 / 4 := ge_norm_le_of_Q_le_one hQw
  have hwR : ‖w‖ < ge_R := lt_of_le_of_lt hnw (by unfold ge_R; linarith [ge_sqrt2_gt_one])
  have hre : 0 < ((ge_R : ℂ) ^ 2 - w ^ 2).re := ge_re_pos_R_sq_sub hwR
  have hS_ne : S ≠ 0 := by
    intro h0
    have hre0 := congrArg Complex.re h0
    rw [Complex.zero_re] at hre0
    linarith [ge_rhpSqrt_re_pos hre]
  have hIS_ne : Complex.I * S ≠ 0 := mul_ne_zero Complex.I_ne_zero hS_ne
  have huv_eq : uv * (Complex.I * S) = Y := div_mul_cancel₀ Y hIS_ne
  have hS2 : S ^ 2 = (ge_R : ℂ) ^ 2 - w ^ 2 := by
    dsimp only [S]
    exact ge_rhpSqrt_sq hre
  have huv2 : uv ^ 2 = w ^ 2 - (ge_r : ℂ) ^ 2 := by
    dsimp only [uv]
    have hden : -((ge_R : ℂ) ^ 2 - w ^ 2) ≠ 0 :=
      neg_ne_zero.2 (by rw [← hS2]; exact pow_ne_zero 2 hS_ne)
    calc
      (Y / (Complex.I * S)) ^ 2 = Y ^ 2 / (Complex.I ^ 2 * S ^ 2) := by ring
      _ = ((w ^ 2 - (ge_r : ℂ) ^ 2) * (w ^ 2 - (ge_R : ℂ) ^ 2)) / (-((ge_R : ℂ) ^ 2 - w ^ 2)) := by
            rw [Complex.I_sq, hS2, hY2]; ring
      _ = (w ^ 2 - (ge_r : ℂ) ^ 2) * (-((ge_R : ℂ) ^ 2 - w ^ 2)) / (-((ge_R : ℂ) ^ 2 - w ^ 2)) := by ring
      _ = w ^ 2 - (ge_r : ℂ) ^ 2 := mul_div_cancel_right₀ _ hden
  have hprod : (w + uv) * (w - uv) = (ge_r : ℂ) ^ 2 := by
    linear_combination -huv2
  have hrne : (ge_r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ge_r_pos.ne'
  have hz0 : z ≠ 0 := by
    intro h0
    have hwuv : w + uv = 0 := by
      dsimp only [z] at h0
      exact (div_eq_zero_iff.1 h0).resolve_right hrne
    rw [hwuv, zero_mul] at hprod
    exact pow_ne_zero 2 hrne hprod.symm
  have hρpos : 0 < ρ := norm_pos_iff.2 hz0
  have hu : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hρpos)]
    exact inv_mul_cancel₀ hρpos.ne'
  have hzu : z = (ρ : ℂ) * u := by
    dsimp only [u]
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hρpos.ne', Complex.ofReal_one, one_mul]
  have hzinv : z⁻¹ = (w - uv) / (ge_r : ℂ) := by
    apply inv_eq_of_mul_eq_one_right
    dsimp only [z]
    rw [div_mul_div_comm, hprod, ← sq, div_self (pow_ne_zero 2 hrne)]
  have hw_rec : w = (ge_r / 2 : ℂ) * (z + z⁻¹) := by
    dsimp only [z]
    rw [hzinv]
    field_simp [hrne]
    ring
  have huv_rec : uv = (ge_r / 2 : ℂ) * (z - z⁻¹) := by
    dsimp only [z]
    rw [hzinv]
    field_simp [hrne]
    ring
  have hstar : star u = u⁻¹ := ge_star_eq_inv hu
  have hw_ell : w = (ge_r / 2 : ℂ) * ((ρ : ℂ) * u + ((ρ⁻¹ : ℝ) : ℂ) * star u) := by
    rw [hw_rec, hzu, hstar, mul_inv, Complex.ofReal_inv]
  have hρ_bnds : ge_e0⁻¹ ≤ ρ ∧ ρ ≤ ge_e0 := by
    rw [hw_ell] at hQw
    exact (ge_Q_ellipse_iff hρpos hu).1 hQw
  exact ⟨hre, hS_ne, huv_eq, hz0, hu, hzu, hρ_bnds.1, hρ_bnds.2, hw_rec, huv_rec⟩

private lemma ge_psiIn_spec {w Y : ℂ} (hQw : ge_Q w ≤ 1)
    (hY2 : Y ^ 2 = (w ^ 2 - (ge_r : ℂ) ^ 2) * (w ^ 2 - (ge_R : ℂ) ^ 2)) :
    ge_psiIn w Y ∈ segreT2 ∧ gaussE_phi (ge_psiIn w Y) = ge_quarticToProj w Y := by
  obtain ⟨hre, _, huv_eq, hz0, hu, hzu, hρ1, hρ2, hw_rec, huv_rec⟩ :=
    ge_in_coords_recover hQw hY2
  set S := ge_rhpSqrt ((ge_R : ℂ) ^ 2 - w ^ 2)
  set uv := Y / (Complex.I * S)
  set z := (w + uv) / (ge_r : ℂ)
  set ρ := ‖z‖
  set u := (((ρ⁻¹ : ℝ) : ℂ) * z)
  set t := (ρ - ge_e0⁻¹) / (ge_e0 - ge_e0⁻¹)
  have hden : 0 < ge_e0 - ge_e0⁻¹ := sub_pos.2 (lt_trans ge_e0_inv_lt_one ge_e0_gt_one)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.2 hρ1) hden.le
  have ht1 : t ≤ 1 := by rw [div_le_one hden]; linarith
  have hq : ‖(⟨Real.sqrt (1 - t ^ 2), t⟩ : ℂ)‖ = 1 := (ge_circle_pair_mem ht0 ht1).1
  have hmem : ge_psiIn w Y ∈ segreT2 := by
    intro i; fin_cases i
    · exact hu
    · exact hq
  refine ⟨hmem, ?_⟩
  have hquad := (ge_phi_eq_on_quadrants hmem).1
    ⟨by dsimp only [ge_psiIn, Matrix.cons_val_one]; exact Real.sqrt_nonneg _, ht0⟩
  rw [hquad]
  have hρ_eq : (1 - t) * ge_e0⁻¹ + t * ge_e0 = ρ := by
    have h1 : 1 - t = (ge_e0 - ρ) / (ge_e0 - ge_e0⁻¹) := by
      dsimp only [t]
      rw [one_sub_div hden.ne']
      ring
    calc
      (1 - t) * ge_e0⁻¹ + t * ge_e0
          = ((ge_e0 - ρ) / (ge_e0 - ge_e0⁻¹)) * ge_e0⁻¹ +
              ((ρ - ge_e0⁻¹) / (ge_e0 - ge_e0⁻¹)) * ge_e0 := by rw [h1]
      _ = ((ge_e0 - ρ) * ge_e0⁻¹ + (ρ - ge_e0⁻¹) * ge_e0) / (ge_e0 - ge_e0⁻¹) := by ring
      _ = ρ * (ge_e0 - ge_e0⁻¹) / (ge_e0 - ge_e0⁻¹) := by ring
      _ = ρ := mul_div_cancel_right₀ ρ hden.ne'
  simp only [ge_q1, ge_psiIn, Matrix.cons_val_zero, Matrix.cons_val_one]
  change ge_quarticToProj
      ((ge_r / 2 : ℂ) * ((((1 - t) * ge_e0⁻¹ + t * ge_e0 : ℝ) : ℂ) * u +
        ((((1 - t) * ge_e0⁻¹ + t * ge_e0 : ℝ) : ℂ) * u)⁻¹))
      ((ge_r / 2 : ℂ) * ((((1 - t) * ge_e0⁻¹ + t * ge_e0 : ℝ) : ℂ) * u -
        ((((1 - t) * ge_e0⁻¹ + t * ge_e0 : ℝ) : ℂ) * u)⁻¹) *
        (Complex.I * ge_rhpSqrt ((ge_R : ℂ) ^ 2 -
          ((ge_r / 2 : ℂ) * ((((1 - t) * ge_e0⁻¹ + t * ge_e0 : ℝ) : ℂ) * u +
            ((((1 - t) * ge_e0⁻¹ + t * ge_e0 : ℝ) : ℂ) * u)⁻¹)) ^ 2))) =
    ge_quarticToProj w Y
  rw [hρ_eq, ← hzu, ← hw_rec, ← huv_rec, huv_eq]

private lemma ge_psiOut_spec {w' Y' : ℂ} (hQw : ge_Q w' ≤ 1)
    (hY2 : Y' ^ 2 = (w' ^ 2 - (ge_r : ℂ) ^ 2) * (w' ^ 2 - (ge_R : ℂ) ^ 2)) :
    let S' := ge_rhpSqrt ((ge_R : ℂ) ^ 2 - w' ^ 2)
    let z' := (w' + Y' / (Complex.I * S')) / (ge_r : ℂ)
    ge_psiOut w' Y' ∈ segreT2 ∧ gaussE_phi (ge_psiOut w' Y') = ge_outToProj z' := by
  intro S' z'
  obtain ⟨_, _, _, hz0, hu0, hzu, hρ1, hρ2, _, _⟩ := ge_in_coords_recover hQw hY2
  set ρ' := ‖z'‖
  set u0 := (((ρ'⁻¹ : ℝ) : ℂ) * z')
  set u := star u0
  set t := (ge_e0 - ρ') / (ge_e0 - ge_e0⁻¹)
  have hden : 0 < ge_e0 - ge_e0⁻¹ := sub_pos.2 (lt_trans ge_e0_inv_lt_one ge_e0_gt_one)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.2 hρ2) hden.le
  have ht1 : t ≤ 1 := by rw [div_le_one hden]; linarith
  have hu : ‖u‖ = 1 := by simpa [u, norm_star] using hu0
  have hq : ‖(⟨-Real.sqrt (1 - t ^ 2), -t⟩ : ℂ)‖ = 1 := (ge_circle_pair_mem ht0 ht1).2
  have hmem : ge_psiOut w' Y' ∈ segreT2 := by
    intro i; fin_cases i
    · exact hu
    · exact hq
  refine ⟨hmem, ?_⟩
  have hquad := (ge_phi_eq_on_quadrants hmem).2.2.1
    ⟨by dsimp only [ge_psiOut, Matrix.cons_val_one]; exact neg_nonpos.2 (Real.sqrt_nonneg _),
      by dsimp only [ge_psiOut, Matrix.cons_val_one]; exact neg_nonpos.2 ht0⟩
  rw [hquad]
  have hρ_eq : (1 - t) * ge_e0 + t * ge_e0⁻¹ = ρ' := by
    have h1 : 1 - t = (ρ' - ge_e0⁻¹) / (ge_e0 - ge_e0⁻¹) := by
      dsimp only [t]
      rw [one_sub_div hden.ne']
      ring
    calc
      (1 - t) * ge_e0 + t * ge_e0⁻¹
          = ((ρ' - ge_e0⁻¹) / (ge_e0 - ge_e0⁻¹)) * ge_e0 +
              ((ge_e0 - ρ') / (ge_e0 - ge_e0⁻¹)) * ge_e0⁻¹ := by rw [h1]
      _ = ((ρ' - ge_e0⁻¹) * ge_e0 + (ge_e0 - ρ') * ge_e0⁻¹) / (ge_e0 - ge_e0⁻¹) := by ring
      _ = ρ' * (ge_e0 - ge_e0⁻¹) / (ge_e0 - ge_e0⁻¹) := by ring
      _ = ρ' := mul_div_cancel_right₀ ρ' hden.ne'
  simp only [ge_q3, ge_psiOut, Matrix.cons_val_zero, Matrix.cons_val_one, neg_neg]
  change ge_outToProj ((((1 - t) * ge_e0 + t * ge_e0⁻¹ : ℝ) : ℂ) * star (star u0)) =
    ge_outToProj z'
  rw [hρ_eq, star_involutive, ← hzu]

private lemma ge_psiAnn_spec {w Y : ℂ} (hQw : 1 < ge_Q w) (hw0 : w ≠ 0) (hQwinv : 1 < ge_Q w⁻¹)
    (hY2 : Y ^ 2 = (w ^ 2 - (ge_r : ℂ) ^ 2) * (w ^ 2 - (ge_R : ℂ) ^ 2)) :
    ge_psiAnn w Y ∈ segreT2 ∧ gaussE_phi (ge_psiAnn w Y) = ge_quarticToProj w Y := by
  set lam : ℝ := Real.sqrt (ge_Q w)
  have hQpos : 0 < ge_Q w := lt_trans zero_lt_one hQw
  have hlam : 1 < lam := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) hQw
  have hlam2 : lam ^ 2 = ge_Q w := Real.sq_sqrt hQpos.le
  set z0 : ℂ := (((lam⁻¹ : ℝ) : ℂ) * w)
  have hz0_Q : ge_Q z0 = 1 := by
    dsimp only [z0]
    rw [ge_Q_smul, inv_pow, hlam2, inv_mul_cancel₀ hQpos.ne']
  obtain ⟨hzB, hzA⟩ := ge_norm_bounds_of_Q_eq_one hz0_Q
  have hzpos : 0 < ‖z0‖ := lt_of_lt_of_le ge_ellB_pos hzB
  have hns : Complex.normSq z0 = ‖z0‖ ^ 2 := Complex.normSq_eq_norm_sq z0
  have hinv_gt : 1 < (Complex.normSq z0)⁻¹ := by
    rw [hns, one_lt_inv₀ (sq_pos_of_pos hzpos)]
    nlinarith
  have hw_eq : w = (lam : ℂ) * z0 := by
    dsimp only [z0]
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (by linarith), Complex.ofReal_one, one_mul]
  have hz0_ne : z0 ≠ 0 := by intro h; rw [h, norm_zero] at hzpos; exact lt_irrefl _ hzpos
  have hwinv_Q : ge_Q w⁻¹ = 1 / (lam * Complex.normSq z0) ^ 2 := by
    have hwinv : w⁻¹ = (((lam * Complex.normSq z0)⁻¹ : ℝ) : ℂ) * star z0 := by
      clear_value z0
      have hc : (Complex.normSq z0 : ℂ) = z0 * star z0 := by rw [Complex.star_def, Complex.mul_conj]
      rw [hw_eq, mul_inv, Complex.ofReal_inv, Complex.ofReal_mul, mul_inv, hc]
      field_simp [hz0_ne, star_ne_zero.2 hz0_ne, Complex.ofReal_ne_zero.2 (by linarith only [hlam] : lam ≠ 0)]
    rw [hwinv, ge_Q_smul, ge_Q_star, hz0_Q, mul_one, inv_pow, one_div]
  have hcs_pos : 0 < Complex.normSq z0 := Complex.normSq_pos.2 hz0_ne
  have hlam_ns : lam * Complex.normSq z0 < 1 := by
    have hsq : (lam * Complex.normSq z0) ^ 2 < 1 := by
      rw [hwinv_Q, one_lt_div (sq_pos_of_pos (mul_pos (by linarith only [hlam]) hcs_pos))] at hQwinv
      exact hQwinv
    nlinarith only [hsq, hlam, hcs_pos]
  have hlam_lt_inv : lam < (Complex.normSq z0)⁻¹ := by
    rw [inv_eq_one_div, lt_div_iff₀ hcs_pos]
    linarith only [hlam_ns]
  set tpos : ℝ := (lam - 1) / ((Complex.normSq z0)⁻¹ - 1)
  have hden : 0 < (Complex.normSq z0)⁻¹ - 1 := sub_pos.2 hinv_gt
  have htpos0 : 0 ≤ tpos := div_nonneg (by linarith only [hlam]) hden.le
  have htpos1 : tpos ≤ 1 := by rw [div_le_one hden]; linarith only [hlam_lt_inv]
  have hQeq : (z0.re / ge_ellA) ^ 2 + (z0.im / ge_ellB) ^ 2 = 1 := hz0_Q
  have hu_pos : ‖(⟨z0.re / ge_ellA, z0.im / ge_ellB⟩ : ℂ)‖ = 1 := by
    have hns_u : Complex.normSq (⟨z0.re / ge_ellA, z0.im / ge_ellB⟩ : ℂ) = 1 := by
      rw [Complex.normSq_apply, ← sq, ← sq]; exact hQeq
    have hsq := Complex.normSq_eq_norm_sq (⟨z0.re / ge_ellA, z0.im / ge_ellB⟩ : ℂ)
    rw [hns_u] at hsq; nlinarith only [hsq, norm_nonneg (⟨z0.re / ge_ellA, z0.im / ge_ellB⟩ : ℂ)]
  have hu_neg : ‖(⟨z0.re / ge_ellA, -z0.im / ge_ellB⟩ : ℂ)‖ = 1 := by
    have hns_u : Complex.normSq (⟨z0.re / ge_ellA, -z0.im / ge_ellB⟩ : ℂ) = 1 := by
      rw [Complex.normSq_apply, ← sq, ← sq, neg_div, neg_sq]; exact hQeq
    have hsq := Complex.normSq_eq_norm_sq (⟨z0.re / ge_ellA, -z0.im / ge_ellB⟩ : ℂ)
    rw [hns_u] at hsq; nlinarith only [hsq, norm_nonneg (⟨z0.re / ge_ellA, -z0.im / ge_ellB⟩ : ℂ)]
  have hc0 : ge_c0 ≠ 0 := by linarith only [ge_c0_gt_one]
  have hzbnd_pos : ge_zbnd (⟨z0.re / ge_ellA, z0.im / ge_ellB⟩ : ℂ) = z0 := by
    have ha := ge_zbnd_re_im (⟨z0.re / ge_ellA, z0.im / ge_ellB⟩ : ℂ)
    apply Complex.ext
    · rw [ha.1]; simp only [ge_ellA]; field_simp [ge_r_pos.ne', hc0]
    · rw [ha.2]; simp only [ge_ellB]; field_simp [ge_r_pos.ne', ge_s0_pos.ne']
  have hzbnd_neg : ge_zbnd (⟨z0.re / ge_ellA, -z0.im / ge_ellB⟩ : ℂ) = star z0 := by
    have ha := ge_zbnd_re_im (⟨z0.re / ge_ellA, -z0.im / ge_ellB⟩ : ℂ)
    apply Complex.ext
    · rw [ha.1, ge_star_re]; simp only [ge_ellA]; field_simp [ge_r_pos.ne', hc0]
    · rw [ha.2, ge_star_im]; simp only [ge_ellB]; field_simp [ge_r_pos.ne', ge_s0_pos.ne']
  have hlam_eq1 : (1 - tpos) + tpos / Complex.normSq z0 = lam := by
    dsimp only [tpos]
    have h1m : 1 - Complex.normSq z0 ≠ 0 := by
      have := hinv_gt
      rw [one_lt_inv₀ hcs_pos] at this
      linarith only [this]
    field_simp [hden.ne', hcs_pos.ne', h1m]
    ring
  have hnw : ‖w‖ = lam * ‖z0‖ := by
    rw [hw_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith only [hlam])]
  have hwB : ge_ellB ≤ ‖w‖ := by rw [hnw]; nlinarith only [hlam, hzB, ge_ellB_pos]
  have hw_Binv : ‖w‖ ≤ ge_ellB⁻¹ := by
    have h1 : ‖w‖ ≤ ‖z0‖⁻¹ := by
      rw [hnw]
      have hlt : lam < (‖z0‖ ^ 2)⁻¹ := by rwa [← hns]
      calc
        lam * ‖z0‖ ≤ (‖z0‖ ^ 2)⁻¹ * ‖z0‖ := mul_le_mul_of_nonneg_right hlt.le hzpos.le
        _ = ‖z0‖⁻¹ := by field_simp [hzpos.ne']
    exact h1.trans ((inv_le_inv₀ hzpos ge_ellB_pos).2 hzB)
  have hwR : ‖w‖ < ge_R := lt_of_le_of_lt hw_Binv ge_ellB_inv_lt_R
  have hre1 : 0 < (1 - (ge_r : ℂ) ^ 2 / w ^ 2).re := ge_re_pos_one_sub_r_div hwB
  have hre2 : 0 < (1 - w ^ 2 / (ge_R : ℂ) ^ 2).re := ge_re_pos_one_sub_div_R hwR
  have hYann2 : (ge_annulusY w) ^ 2 = Y ^ 2 := by
    rw [hY2]
    unfold ge_annulusY
    calc
      (Complex.I * (ge_R : ℂ) * w * ge_rhpSqrt (1 - (ge_r : ℂ) ^ 2 / w ^ 2) *
          ge_rhpSqrt (1 - w ^ 2 / (ge_R : ℂ) ^ 2)) ^ 2
          = (-1) * (ge_R : ℂ) ^ 2 * w ^ 2 * (1 - (ge_r : ℂ) ^ 2 / w ^ 2) *
              (1 - w ^ 2 / (ge_R : ℂ) ^ 2) := by
              rw [mul_pow, mul_pow, mul_pow, mul_pow, Complex.I_sq, ge_rhpSqrt_sq hre1,
                ge_rhpSqrt_sq hre2]
      _ = (w ^ 2 - (ge_r : ℂ) ^ 2) * (w ^ 2 - (ge_R : ℂ) ^ 2) := by
            have hRne : (ge_R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ge_R_pos.ne'
            field_simp [hw0, hRne]
            ring
  have hYann_ne : ge_annulusY w ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero, hY2] at hYann2
    rcases mul_eq_zero.1 hYann2.symm with hw_eq_r | hw_eq_R
    · have hnorm_eq : ‖w ^ 2‖ = ‖(ge_r : ℂ) ^ 2‖ := by rw [sub_eq_zero.1 hw_eq_r]
      rw [norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ge_r_pos] at hnorm_eq
      have : ‖w‖ = ge_r := by nlinarith only [hnorm_eq, norm_nonneg w, ge_r_pos]
      linarith only [this, ge_ellB_gt_r, hwB]
    · have hnorm_eq : ‖w ^ 2‖ = ‖(ge_R : ℂ) ^ 2‖ := by rw [sub_eq_zero.1 hw_eq_R]
      rw [norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ge_R_pos] at hnorm_eq
      have : ‖w‖ = ge_R := by nlinarith only [hnorm_eq, norm_nonneg w, ge_R_pos]
      linarith only [this, hwR]
  have hquot : Y / ge_annulusY w = 1 ∨ Y / ge_annulusY w = -1 := by
    have hmul : (Y / ge_annulusY w - 1) * (Y / ge_annulusY w + 1) = 0 := by
      have hsq : (Y / ge_annulusY w) ^ 2 = 1 := by
        rw [div_pow, ← hYann2, div_self (pow_ne_zero 2 hYann_ne)]
      linear_combination hsq
    rcases mul_eq_zero.1 hmul with h1 | h1
    · left; exact sub_eq_zero.1 h1
    · right; exact eq_neg_of_add_eq_zero_left h1
  dsimp only [ge_psiAnn]
  split_ifs with hsgn
  · have hY_eq : Y = ge_annulusY w := by
      rcases hquot with h1 | h1
      · exact (div_eq_one_iff_eq hYann_ne).1 h1
      · rw [h1] at hsgn; simp at hsgn; linarith only [hsgn]
    have hq : ‖(⟨-tpos, Real.sqrt (1 - tpos ^ 2)⟩ : ℂ)‖ = 1 := by
      have hnn : 0 ≤ 1 - tpos ^ 2 := by nlinarith only [htpos0, htpos1]
      have hsq_r := Real.mul_self_sqrt hnn
      have hns1 : Complex.normSq (⟨-tpos, Real.sqrt (1 - tpos ^ 2)⟩ : ℂ) = 1 := by
        rw [Complex.normSq_apply]; linarith only [hsq_r]
      have hsq := Complex.normSq_eq_norm_sq (⟨-tpos, Real.sqrt (1 - tpos ^ 2)⟩ : ℂ)
      rw [hns1] at hsq; nlinarith only [hsq, norm_nonneg (⟨-tpos, Real.sqrt (1 - tpos ^ 2)⟩ : ℂ)]
    have hmem : ![⟨z0.re / ge_ellA, z0.im / ge_ellB⟩,
        ⟨-tpos, Real.sqrt (1 - tpos ^ 2)⟩] ∈ segreT2 := by
      intro i; fin_cases i
      · exact hu_pos
      · exact hq
    refine ⟨hmem, ?_⟩
    have hquad := (ge_phi_eq_on_quadrants hmem).2.1 ⟨by simp; exact htpos0, by simp⟩
    rw [hquad]
    dsimp only [ge_q2, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [neg_neg, hzbnd_pos, hlam_eq1, ← hw_eq, hY_eq]
  · have hY_eq : Y = -ge_annulusY w := by
      rcases hquot with h1 | h1
      · rw [h1] at hsgn; simp at hsgn
      · exact div_eq_iff hYann_ne |>.1 h1 |>.trans (by ring)
    set t := 1 - tpos
    have ht0 : 0 ≤ t := by linarith only [htpos1]
    have ht1 : t ≤ 1 := by linarith only [htpos0]
    have hq : ‖(⟨t, -Real.sqrt (1 - t ^ 2)⟩ : ℂ)‖ = 1 := by
      have hnn : 0 ≤ 1 - t ^ 2 := by nlinarith only [ht0, ht1]
      have hsq_r := Real.mul_self_sqrt hnn
      have hns1 : Complex.normSq (⟨t, -Real.sqrt (1 - t ^ 2)⟩ : ℂ) = 1 := by
        rw [Complex.normSq_apply]; simp only [mul_neg, neg_mul, neg_neg]
        linarith only [hsq_r]
      have hsq := Complex.normSq_eq_norm_sq (⟨t, -Real.sqrt (1 - t ^ 2)⟩ : ℂ)
      rw [hns1] at hsq; nlinarith only [hsq, norm_nonneg (⟨t, -Real.sqrt (1 - t ^ 2)⟩ : ℂ)]
    have hmem : ![⟨z0.re / ge_ellA, -z0.im / ge_ellB⟩,
        ⟨t, -Real.sqrt (1 - t ^ 2)⟩] ∈ segreT2 := by
      intro i; fin_cases i
      · exact hu_neg
      · exact hq
    refine ⟨hmem, ?_⟩
    have hquad := (ge_phi_eq_on_quadrants hmem).2.2.2 ⟨by simp; exact ht0, by simp⟩
    rw [hquad]
    have hlam_eq2 : (1 - t) / Complex.normSq (star z0) + t = lam := by
      rw [show Complex.normSq (star z0) = Complex.normSq z0 from Complex.normSq_conj z0]
      dsimp only [t]
      calc
        (1 - (1 - tpos)) / Complex.normSq z0 + (1 - tpos)
            = (1 - tpos) + tpos / Complex.normSq z0 := by ring
        _ = lam := hlam_eq1
    have hstarw : (lam : ℂ) * star (star z0) = w := by rw [star_involutive, ← hw_eq]
    dsimp only [ge_q4, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hzbnd_neg, hlam_eq2, hstarw, hY_eq]

theorem gaussE_psi_mapsTo : Set.MapsTo gaussE_psi gaussE segreT2 := by
  classical
  intro P hP
  unfold gaussE_psi
  by_cases hp22 : P (2, 2) = 0
  · rw [if_pos hp22]
    have ht0 : 0 ≤ ge_tInf := by
      unfold ge_tInf
      exact div_nonneg (sub_nonneg.2 ge_e0_gt_one.le)
        (sub_pos.2 (lt_trans ge_e0_inv_lt_one ge_e0_gt_one)).le
    have ht1 : ge_tInf ≤ 1 := by
      unfold ge_tInf
      rw [div_le_one (sub_pos.2 (lt_trans ge_e0_inv_lt_one ge_e0_gt_one))]
      linarith [ge_e0_inv_lt_one]
    intro i; fin_cases i
    · simp
    · simpa [ge_qInf] using (ge_circle_pair_mem ht0 ht1).2
  · rw [if_neg hp22]
    dsimp only
    by_cases hcase1 : P (0, 2) / P (2, 2) ≠ (ge_R : ℂ) ∧
        ge_Q (((ge_R : ℂ) * (P (0, 2) / P (2, 2)) + 1) / (P (0, 2) / P (2, 2) - (ge_R : ℂ))) ≤ 1
    · rw [if_pos hcase1]
      obtain ⟨_, hcub⟩ := ge_xy_eq_and_cubic hP hp22
      exact (ge_psiIn_spec hcase1.2 (ge_quartic_eq_of_cubic hcub hcase1.1)).1
    · rw [if_neg hcase1]
      by_cases hcase2 : (ge_R : ℂ) * (P (0, 2) / P (2, 2)) + 1 ≠ 0 ∧
          ge_Q ((P (0, 2) / P (2, 2) - (ge_R : ℂ)) / ((ge_R : ℂ) * (P (0, 2) / P (2, 2)) + 1)) ≤ 1
      · rw [if_pos hcase2]
        obtain ⟨_, hcub⟩ := ge_xy_eq_and_cubic hP hp22
        exact (ge_psiOut_spec hcase2.2 (ge_quartic_inv_eq_of_cubic hcub hcase2.1)).1
      · rw [if_neg hcase2]
        obtain ⟨_, hcub⟩ := ge_xy_eq_and_cubic hP hp22
        set x := P (0, 2) / P (2, 2)
        set y := P (1, 2) / P (2, 2)
        set w := ((ge_R : ℂ) * x + 1) / (x - (ge_R : ℂ))
        have hxR : x ≠ (ge_R : ℂ) := by
          intro hx
          apply hcase2
          have hRx : (ge_R : ℂ) * x + 1 ≠ 0 := by
            rw [hx, ← sq, ge_R_sq_add_one_c]
            refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) ?_
            · exact Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
            · exact Complex.ofReal_ne_zero.2 ge_R_pos.ne'
          refine ⟨hRx, ?_⟩
          have hw0 : (x - (ge_R : ℂ)) / ((ge_R : ℂ) * x + 1) = 0 := by rw [hx, sub_self, zero_div]
          rw [hw0]
          simp [ge_Q]
        have hRx : (ge_R : ℂ) * x + 1 ≠ 0 := by
          intro h0
          apply hcase1
          refine ⟨hxR, ?_⟩
          have hw0 : w = 0 := by dsimp only [w]; rw [h0, zero_div]
          rw [hw0]
          simp [ge_Q]
        have hw0 : w ≠ 0 := div_ne_zero hRx (sub_ne_zero.2 hxR)
        have hQw1 : 1 < ge_Q w := lt_of_not_ge fun h => hcase1 ⟨hxR, h⟩
        have hQwinv : 1 < ge_Q w⁻¹ := by
          have hw_inv : w⁻¹ = (x - (ge_R : ℂ)) / ((ge_R : ℂ) * x + 1) := by dsimp only [w]; rw [inv_div]
          rw [hw_inv]
          exact lt_of_not_ge fun h => hcase2 ⟨hRx, h⟩
        exact (ge_psiAnn_spec hQw1 hw0 hQwinv (ge_quartic_eq_of_cubic hcub hxR)).1

theorem gaussE_phi_psi {P : HSpace 2} (hP : P ∈ gaussE) :
    gaussE_phi (gaussE_psi P) = P := by
  classical
  unfold gaussE_psi
  by_cases hp22 : P (2, 2) = 0
  · rw [if_pos hp22]
    have hPinf := ge_P_eq_inf_of_z2_zero hP hp22
    have ht0 : 0 ≤ ge_tInf := by
      unfold ge_tInf
      exact div_nonneg (sub_nonneg.2 ge_e0_gt_one.le)
        (sub_pos.2 (lt_trans ge_e0_inv_lt_one ge_e0_gt_one)).le
    have ht1 : ge_tInf ≤ 1 := by
      unfold ge_tInf
      rw [div_le_one (sub_pos.2 (lt_trans ge_e0_inv_lt_one ge_e0_gt_one))]
      linarith [ge_e0_inv_lt_one]
    have hmem : ![1, ge_qInf] ∈ segreT2 := by
      intro i
      fin_cases i
      · simp
      · exact (ge_circle_pair_mem ht0 ht1).2
    have hquad := (ge_phi_eq_on_quadrants hmem).2.2.1
      ⟨by dsimp [ge_qInf]; linarith [Real.sqrt_nonneg (1 - ge_tInf ^ 2)], by dsimp [ge_qInf]; linarith⟩
    rw [hquad]
    have hρ1 : (1 - ge_tInf) * ge_e0 + ge_tInf * ge_e0⁻¹ = 1 := by
      have hden : ge_e0 - ge_e0⁻¹ ≠ 0 := (sub_pos.2 (lt_trans ge_e0_inv_lt_one ge_e0_gt_one)).ne'
      have h : ge_tInf * (ge_e0 - ge_e0⁻¹) = ge_e0 - 1 := div_mul_cancel₀ _ hden
      linear_combination (-1 : ℝ) * h
    simp only [ge_q3, ge_qInf, Matrix.cons_val_zero, Matrix.cons_val_one, neg_neg, star_one,
      mul_one]
    change ge_outToProj (((1 - ge_tInf) * ge_e0 + ge_tInf * ge_e0⁻¹ : ℝ) : ℂ) = P
    rw [hρ1, Complex.ofReal_one, ge_outToProj]
    have hS_ne : ge_rhpSqrt ((ge_R : ℂ) ^ 2 - ((ge_r / 2 : ℂ) * (1 + 1⁻¹)) ^ 2) ≠ 0 := by
      intro h0
      have hre := ge_re_pos_R_sq_sub (w := (ge_r : ℂ)) (by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ge_r_pos]
        unfold ge_r ge_R; linarith [ge_sqrt2_gt_one])
      have heq : (ge_r / 2 : ℂ) * (1 + 1⁻¹) = (ge_r : ℂ) := by ring
      rw [heq] at h0
      have hre0 := congrArg Complex.re h0
      rw [Complex.zero_re] at hre0
      linarith [ge_rhpSqrt_re_pos hre]
    have hc : 2 * (Real.sqrt 2 : ℂ) * Complex.I * 1 * (1 + 1) *
        ge_rhpSqrt ((ge_R : ℂ) ^ 2 - ((ge_r / 2 : ℂ) * (1 + 1⁻¹)) ^ 2) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ?_)
        Complex.I_ne_zero) one_ne_zero) (by norm_num)) hS_ne
      exact Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
    rw [hPinf, ← ret_projPt_smul hc ![0, 1, 0]]
    congr 1
    refine ge_vec3_ext ?_ ?_ ?_ <;> simp
  · rw [if_neg hp22]
    dsimp only
    by_cases hcase1 : P (0, 2) / P (2, 2) ≠ (ge_R : ℂ) ∧
        ge_Q (((ge_R : ℂ) * (P (0, 2) / P (2, 2)) + 1) / (P (0, 2) / P (2, 2) - (ge_R : ℂ))) ≤ 1
    · rw [if_pos hcase1]
      obtain ⟨hPxy, hcub⟩ := ge_xy_eq_and_cubic hP hp22
      rw [(ge_psiIn_spec hcase1.2 (ge_quartic_eq_of_cubic hcub hcase1.1)).2,
        ge_quarticToProj_eq_xy hcase1.1, ← hPxy]
    · rw [if_neg hcase1]
      by_cases hcase2 : (ge_R : ℂ) * (P (0, 2) / P (2, 2)) + 1 ≠ 0 ∧
          ge_Q ((P (0, 2) / P (2, 2) - (ge_R : ℂ)) / ((ge_R : ℂ) * (P (0, 2) / P (2, 2)) + 1)) ≤ 1
      · rw [if_pos hcase2]
        obtain ⟨hPxy, hcub⟩ := ge_xy_eq_and_cubic hP hp22
        set x := P (0, 2) / P (2, 2)
        set y := P (1, 2) / P (2, 2)
        set w' := (x - (ge_R : ℂ)) / ((ge_R : ℂ) * x + 1)
        set Y' := 4 * (Real.sqrt 2 : ℂ) * (ge_R : ℂ) * y / ((ge_R : ℂ) * x + 1) ^ 2
        have hY'2 := ge_quartic_inv_eq_of_cubic hcub hcase2.1
        rw [(ge_psiOut_spec hcase2.2 hY'2).2]
        obtain ⟨_, _, _, hz'0, _, _, _, _, hw'_rec, huv'_rec⟩ := ge_in_coords_recover hcase2.2 hY'2
        set S' := ge_rhpSqrt ((ge_R : ℂ) ^ 2 - w' ^ 2)
        set z' := (w' + Y' / (Complex.I * S')) / (ge_r : ℂ)
        have hz'1 : z' ≠ 1 := by
          intro hz1
          have hw'r : w' = (ge_r : ℂ) := by rw [hw'_rec, hz1]; ring
          have hcontra : x - (ge_R : ℂ) = (ge_r : ℂ) * ((ge_R : ℂ) * x + 1) := by
            dsimp only [w'] at hw'r
            exact (div_eq_iff hcase2.1).1 hw'r
          have hbad : (ge_r : ℂ) + (ge_R : ℂ) = 0 := by
            linear_combination (-1 : ℂ) * hcontra - x * ge_r_mul_R_c
          have hreal : ge_r + ge_R = 0 := by exact_mod_cast hbad
          linarith [ge_r_pos, ge_R_pos]
        rw [ge_outToProj_eq_inv hz'0 hz'1, ← hw'_rec]
        have hY'_eq : (ge_r / 2 : ℂ) * (z' - z'⁻¹) * (Complex.I * S') = Y' := by
          rw [← huv'_rec]
          exact div_mul_cancel₀ Y' (mul_ne_zero Complex.I_ne_zero (by
            have hnw : ‖w'‖ ≤ 3 / 4 := ge_norm_le_of_Q_le_one hcase2.2
            have hwR : ‖w'‖ < ge_R := lt_of_le_of_lt hnw (by unfold ge_R; linarith [ge_sqrt2_gt_one])
            intro h0
            have hre0 := congrArg Complex.re h0
            rw [Complex.zero_re] at hre0
            linarith [ge_rhpSqrt_re_pos (ge_re_pos_R_sq_sub hwR)]))
        rw [hY'_eq, ge_invProj_eq_xy hcase2.1, ← hPxy]
      · rw [if_neg hcase2]
        obtain ⟨hPxy, hcub⟩ := ge_xy_eq_and_cubic hP hp22
        set x := P (0, 2) / P (2, 2)
        set y := P (1, 2) / P (2, 2)
        set w := ((ge_R : ℂ) * x + 1) / (x - (ge_R : ℂ))
        have hxR : x ≠ (ge_R : ℂ) := by
          intro hx; apply hcase2
          have hRx : (ge_R : ℂ) * x + 1 ≠ 0 := by
            rw [hx, ← sq, ge_R_sq_add_one_c]
            refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) ?_
            · exact Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
            · exact Complex.ofReal_ne_zero.2 ge_R_pos.ne'
          refine ⟨hRx, ?_⟩
          have hw0 : (x - (ge_R : ℂ)) / ((ge_R : ℂ) * x + 1) = 0 := by rw [hx, sub_self, zero_div]
          rw [hw0]; simp [ge_Q]
        have hRx : (ge_R : ℂ) * x + 1 ≠ 0 := by
          intro h0; apply hcase1
          refine ⟨hxR, ?_⟩
          have hw0 : w = 0 := by dsimp only [w]; rw [h0, zero_div]
          rw [hw0]; simp [ge_Q]
        have hw0 : w ≠ 0 := div_ne_zero hRx (sub_ne_zero.2 hxR)
        have hQw1 : 1 < ge_Q w := lt_of_not_ge fun h => hcase1 ⟨hxR, h⟩
        have hQwinv : 1 < ge_Q w⁻¹ := by
          have hw_inv : w⁻¹ = (x - (ge_R : ℂ)) / ((ge_R : ℂ) * x + 1) := by dsimp only [w]; rw [inv_div]
          rw [hw_inv]
          exact lt_of_not_ge fun h => hcase2 ⟨hRx, h⟩
        rw [(ge_psiAnn_spec hQw1 hw0 hQwinv (ge_quartic_eq_of_cubic hcub hxR)).2,
          ge_quarticToProj_eq_xy hxR, ← hPxy]

theorem gaussE_psi_phi {p : Fin 2 → ℂ} (hp : p ∈ segreT2) :
    gaussE_psi (gaussE_phi p) = p := by
  classical
  have hu : ‖p 0‖ = 1 := hp 0
  have hq : ‖p 1‖ = 1 := hp 1
  have hquad := ge_phi_eq_on_quadrants hp
  by_cases hq1 : 0 ≤ (p 1).re ∧ 0 ≤ (p 1).im
  · -- Case 1: Q1 (includes q = 1 and q = I)
    rw [hquad.1 hq1]
    set t : ℝ := (p 1).im
    set ρ : ℝ := (1 - t) * ge_e0⁻¹ + t * ge_e0
    have him_le : (p 1).im ≤ 1 := (Complex.im_le_norm (p 1)).trans hq.le
    have hρ1 : ge_e0⁻¹ ≤ ρ := by dsimp only [ρ]; nlinarith [hq1.2, ge_e0_inv_lt_one, ge_e0_gt_one]
    have hρ2 : ρ ≤ ge_e0 := by dsimp only [ρ]; nlinarith [hq1.2, ge_e0_inv_lt_one, ge_e0_gt_one]
    obtain ⟨_, hnz, hQw, _, hwR, hre, _⟩ := ge_in_bounds hu hρ1 hρ2
    set z : ℂ := (ρ : ℂ) * p 0
    set w : ℂ := (ge_r / 2 : ℂ) * (z + z⁻¹)
    set uv : ℂ := (ge_r / 2 : ℂ) * (z - z⁻¹)
    set Y : ℂ := uv * (Complex.I * ge_rhpSqrt ((ge_R : ℂ) ^ 2 - w ^ 2))
    have hw_neR : w ≠ (ge_R : ℂ) := fun h => by
      rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ge_R_pos] at hwR; linarith
    obtain ⟨hp22, hxR, hwx, hYx⟩ := ge_recover_wY_from_quartic (Y := Y) hw_neR
    change gaussE_psi (ge_quarticToProj w Y) = p
    unfold gaussE_psi
    rw [if_neg hp22]
    dsimp only
    rw [if_pos ⟨hxR, by rw [hwx]; exact hQw⟩, hwx, hYx]
    have hS_ne : Complex.I * ge_rhpSqrt ((ge_R : ℂ) ^ 2 - w ^ 2) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero fun h0 => by
        have hre0 := congrArg Complex.re h0
        rw [Complex.zero_re] at hre0
        linarith [ge_rhpSqrt_re_pos hre]
    have huv_back : Y / (Complex.I * ge_rhpSqrt ((ge_R : ℂ) ^ 2 - w ^ 2)) = uv :=
      mul_div_cancel_right₀ uv hS_ne
    have hz_back : (w + uv) / (ge_r : ℂ) = z := by
      dsimp only [w, uv]
      have hrne : (ge_r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ge_r_pos.ne'
      field_simp [hrne]; ring
    have hu_back : (((‖z‖⁻¹ : ℝ) : ℂ) * z) = p 0 := by
      rw [hnz]
      have hρpos : 0 < ρ := lt_of_lt_of_le ge_e0_inv_pos hρ1
      dsimp only [z]
      rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hρpos.ne', Complex.ofReal_one, one_mul]
    have ht_back : (‖z‖ - ge_e0⁻¹) / (ge_e0 - ge_e0⁻¹) = t := by
      have hden : ge_e0 - ge_e0⁻¹ ≠ 0 := (sub_pos.2 (lt_trans ge_e0_inv_lt_one ge_e0_gt_one)).ne'
      rw [hnz, div_eq_iff hden]
      dsimp only [ρ]
      ring
    have hq_re : (p 1).re = Real.sqrt (1 - t ^ 2) := by
      have h1 := Complex.normSq_eq_norm_sq (p 1)
      have h2 := Complex.normSq_apply (p 1)
      rw [hq] at h1
      have hsq : (p 1).re ^ 2 = 1 - t ^ 2 := by dsimp only [t]; nlinarith only [h1, h2]
      rw [← hsq, Real.sqrt_sq hq1.1]
    have hq_back : (⟨Real.sqrt (1 - t ^ 2), t⟩ : ℂ) = p 1 :=
      Complex.ext hq_re.symm rfl
    unfold ge_psiIn
    dsimp only
    rw [huv_back, hz_back, hu_back, ht_back, hq_back]
    funext i; fin_cases i <;> simp
  · by_cases hq3 : (p 1).re ≤ 0 ∧ (p 1).im ≤ 0
    · -- Case 2: Q3 (includes q = -1 and q = -I)
      rw [hquad.2.2.1 hq3]
      set t : ℝ := -(p 1).im
      have ht0 : 0 ≤ t := by linarith [hq3.2]
      have ht1 : t ≤ 1 := by
        have := Complex.im_le_norm (-(p 1))
        simp only [Complex.neg_im, norm_neg, hq] at this; exact this
      set ρ' : ℝ := (1 - t) * ge_e0 + t * ge_e0⁻¹
      have hρ1 : ge_e0⁻¹ ≤ ρ' := by dsimp only [ρ']; nlinarith [ge_e0_inv_lt_one, ge_e0_gt_one]
      have hρ2 : ρ' ≤ ge_e0 := by dsimp only [ρ']; nlinarith [ge_e0_inv_lt_one, ge_e0_gt_one]
      have hus : ‖star (p 0)‖ = 1 := by simpa [norm_star] using hu
      obtain ⟨hz'0, hnz', hQw', _, hw'R, hre', _⟩ := ge_in_bounds hus hρ1 hρ2
      set z' : ℂ := (ρ' : ℂ) * star (p 0)
      set w' : ℂ := (ge_r / 2 : ℂ) * (z' + z'⁻¹)
      set uv' : ℂ := (ge_r / 2 : ℂ) * (z' - z'⁻¹)
      set Y' : ℂ := uv' * (Complex.I * ge_rhpSqrt ((ge_R : ℂ) ^ 2 - w' ^ 2))
      by_cases hz'1 : z' = 1
      · have hp22 : ge_outToProj z' (2, 2) = 0 := by
          simp [ge_outToProj, projPt, hz'1]
        have hu1 : p 0 = 1 := by
          have h1 : (ρ' : ℂ) * star (p 0) = 1 := hz'1
          have hn := congrArg norm h1
          simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (lt_of_lt_of_le ge_e0_inv_pos hρ1), norm_star, hu, mul_one, norm_one] at hn
          rw [hn, Complex.ofReal_one, one_mul] at h1
          simpa using congrArg star h1
        have ht_inf : t = ge_tInf := by
          have hρ'1 : ρ' = 1 := by simpa [hnz'] using congrArg norm hz'1
          unfold ge_tInf
          have hden : ge_e0 - ge_e0⁻¹ ≠ 0 := (sub_pos.2 (lt_trans ge_e0_inv_lt_one ge_e0_gt_one)).ne'
          rw [eq_div_iff hden]
          dsimp only [ρ'] at hρ'1
          linear_combination (-1 : ℝ) * hρ'1
        have hq_inf : p 1 = ge_qInf := by
          have h1 := Complex.normSq_eq_norm_sq (p 1)
          have h2 := Complex.normSq_apply (p 1)
          rw [hq] at h1
          have hsq : (-(p 1).re) ^ 2 = 1 - t ^ 2 := by dsimp only [t]; nlinarith
          have hre_q : (p 1).re = -Real.sqrt (1 - ge_tInf ^ 2) := by
            rw [← ht_inf, ← hsq, Real.sqrt_sq (by linarith [hq3.1])]; ring
          exact Complex.ext hre_q (by dsimp only [ge_qInf, t] at *; linarith)
        change gaussE_psi (ge_outToProj z') = p
        unfold gaussE_psi
        rw [if_pos hp22]
        funext i; fin_cases i <;> simp [hu1, hq_inf]
      · obtain ⟨hp22, hRx, hw'x, hY'x⟩ := ge_recover_wY_from_out hz'0 hz'1
        have hQ_not : ¬((ge_outToProj z' (0, 2) / ge_outToProj z' (2, 2)) ≠ (ge_R : ℂ) ∧
            ge_Q (((ge_R : ℂ) * (ge_outToProj z' (0, 2) / ge_outToProj z' (2, 2)) + 1) /
              (ge_outToProj z' (0, 2) / ge_outToProj z' (2, 2) - (ge_R : ℂ))) ≤ 1) := by
          rintro ⟨hxR, hQw⟩
          have hw'_ne0 : w' ≠ 0 := by
            intro hw'0
            have hxeq : ge_outToProj z' (0, 2) / ge_outToProj z' (2, 2) = (ge_R : ℂ) := by
              have h1 : (ge_outToProj z' (0, 2) / ge_outToProj z' (2, 2) - (ge_R : ℂ)) /
                  ((ge_R : ℂ) * (ge_outToProj z' (0, 2) / ge_outToProj z' (2, 2)) + 1) = w' := hw'x
              rw [hw'0] at h1
              exact sub_eq_zero.1 ((div_eq_zero_iff.1 h1).resolve_right hRx)
            exact hxR hxeq
          have hwinv : ((ge_R : ℂ) * (ge_outToProj z' (0, 2) / ge_outToProj z' (2, 2)) + 1) /
              (ge_outToProj z' (0, 2) / ge_outToProj z' (2, 2) - (ge_R : ℂ)) = w'⁻¹ := by
            rw [← inv_div, hw'x]
          rw [hwinv] at hQw
          have hnw : ‖w'‖ ≤ 3 / 4 := ge_norm_le_of_Q_le_one hQw'
          have hnw_inv : ‖w'⁻¹‖ ≤ 3 / 4 := ge_norm_le_of_Q_le_one hQw
          rw [norm_inv] at hnw_inv
          have hposw : 0 < ‖w'‖ := norm_pos_iff.2 hw'_ne0
          have hge1 : 4 / 3 ≤ ‖w'‖ := by rw [inv_le_iff_one_le_mul₀ hposw] at hnw_inv; linarith
          linarith
        change gaussE_psi (ge_outToProj z') = p
        unfold gaussE_psi
        rw [if_neg hp22]
        dsimp only
        rw [if_neg hQ_not]
        rw [if_pos ⟨hRx, by rw [hw'x]; exact hQw'⟩, hw'x, hY'x]
        have hS_ne : Complex.I * ge_rhpSqrt ((ge_R : ℂ) ^ 2 - w' ^ 2) ≠ 0 :=
          mul_ne_zero Complex.I_ne_zero fun h0 => by
            have hre0 := congrArg Complex.re h0
            rw [Complex.zero_re] at hre0
            linarith [ge_rhpSqrt_re_pos hre']
        have huv_back : Y' / (Complex.I * ge_rhpSqrt ((ge_R : ℂ) ^ 2 - w' ^ 2)) = uv' :=
          mul_div_cancel_right₀ uv' hS_ne
        have hz'_back : (w' + uv') / (ge_r : ℂ) = z' := by
          dsimp only [w', uv']
          have hrne : (ge_r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ge_r_pos.ne'
          field_simp [hrne]; ring
        have hu_back : star ((((‖z'‖⁻¹ : ℝ) : ℂ) * z')) = p 0 := by
          rw [hnz']
          have hρpos : 0 < ρ' := lt_of_lt_of_le ge_e0_inv_pos hρ1
          dsimp only [z']
          rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hρpos.ne', Complex.ofReal_one,
            one_mul, star_involutive]
        have ht_back : (ge_e0 - ‖z'‖) / (ge_e0 - ge_e0⁻¹) = t := by
          have hden : ge_e0 - ge_e0⁻¹ ≠ 0 := (sub_pos.2 (lt_trans ge_e0_inv_lt_one ge_e0_gt_one)).ne'
          rw [hnz', div_eq_iff hden]
          dsimp only [ρ']
          ring
        have hq_re : (p 1).re = -Real.sqrt (1 - t ^ 2) := by
          have h1 := Complex.normSq_eq_norm_sq (p 1)
          have h2 := Complex.normSq_apply (p 1)
          rw [hq] at h1
          have hsq : (-(p 1).re) ^ 2 = 1 - t ^ 2 := by dsimp only [t]; nlinarith only [h1, h2]
          rw [← hsq, Real.sqrt_sq (by linarith [hq3.1])]; ring
        have hq_back : (⟨-Real.sqrt (1 - t ^ 2), -t⟩ : ℂ) = p 1 :=
          Complex.ext hq_re.symm (by dsimp only [t]; ring)
        unfold ge_psiOut
        dsimp only
        rw [huv_back, hz'_back, hu_back, ht_back, hq_back]
        funext i; fin_cases i <;> simp
    · by_cases hi0 : 0 ≤ (p 1).im
      · -- Case 3: Strict Q2 ((p 1).re < 0 ∧ 0 < (p 1).im)
        have hre_neg : (p 1).re < 0 := lt_of_not_ge fun h => hq1 ⟨h, hi0⟩
        have him_pos : 0 < (p 1).im := lt_of_le_of_ne hi0 fun h => hq3 ⟨hre_neg.le, h.symm.le⟩
        rw [hquad.2.1 ⟨hre_neg.le, hi0⟩]
        set t : ℝ := -(p 1).re
        have ht_pos : 0 < t := by linarith
        have ht_lt1 : t < 1 := by
          have h1 := Complex.normSq_eq_norm_sq (p 1)
          have h2 := Complex.normSq_apply (p 1)
          rw [hq] at h1
          have hsq : t ^ 2 < 1 := by dsimp only [t]; nlinarith [sq_pos_of_pos him_pos]
          nlinarith
        obtain ⟨hzB, hzA, hwB, hw_inv, _, hwR, hw0, _, _, _⟩ :=
          ge_annulus_bounds hu ht_pos.le ht_lt1.le
        set z0 := ge_zbnd (p 0)
        set lam : ℝ := (1 - t) + t / Complex.normSq z0
        set w : ℂ := (lam : ℂ) * z0
        have hz0_Q : ge_Q z0 = 1 := ge_Q_zbnd hu
        have hz0_ne : z0 ≠ 0 := ge_zbnd_ne_zero hu
        have hz0_pos : 0 < ‖z0‖ := lt_of_lt_of_le ge_ellB_pos hzB
        have hns : Complex.normSq z0 = ‖z0‖ ^ 2 := Complex.normSq_eq_norm_sq z0
        have hz0_lt1 : Complex.normSq z0 < 1 := by rw [hns]; nlinarith only [hzB, hzA, hz0_pos]
        have hinv_gt : 1 < (Complex.normSq z0)⁻¹ := (one_lt_inv₀ (Complex.normSq_pos.2 hz0_ne)).2 hz0_lt1
        have hlam_gt1 : 1 < lam := by
          dsimp only [lam]; rw [div_eq_mul_inv]; nlinarith only [ht_pos, hinv_gt]
        have hlam_lt_inv : lam < (Complex.normSq z0)⁻¹ := by
          dsimp only [lam]; rw [div_eq_mul_inv]; nlinarith only [ht_lt1, hinv_gt]
        have hQw : 1 < ge_Q w := by
          dsimp only [w]; rw [ge_Q_smul, hz0_Q, mul_one]; nlinarith only [hlam_gt1]
        have hw_neR : w ≠ (ge_R : ℂ) := fun h => by
          rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ge_R_pos] at hwR; linarith only [hwR]
        obtain ⟨hp22, hxR, hwx, hYx⟩ := ge_recover_wY_from_quartic (Y := ge_annulusY w) hw_neR
        have hx_ne : (ge_R : ℂ) * (ge_quarticToProj w (ge_annulusY w) (0, 2) /
            ge_quarticToProj w (ge_annulusY w) (2, 2)) + 1 ≠ 0 := by
          intro h0; exact hw0 (by rw [← hwx, h0, zero_div])
        have hwinv_eq : (ge_quarticToProj w (ge_annulusY w) (0, 2) / ge_quarticToProj w (ge_annulusY w) (2, 2) -
            (ge_R : ℂ)) / ((ge_R : ℂ) * (ge_quarticToProj w (ge_annulusY w) (0, 2) /
            ge_quarticToProj w (ge_annulusY w) (2, 2)) + 1) = w⁻¹ := by
          rw [← inv_div, hwx]
        have hwinv_form : w⁻¹ = (((lam * Complex.normSq z0)⁻¹ : ℝ) : ℂ) * star z0 := by
          have hc : (Complex.normSq z0 : ℂ) = z0 * star z0 := by rw [Complex.star_def, Complex.mul_conj]
          dsimp only [w]
          rw [mul_inv, Complex.ofReal_inv, Complex.ofReal_mul, mul_inv, hc]
          field_simp [hz0_ne, star_ne_zero.2 hz0_ne, Complex.ofReal_ne_zero.2 (by linarith only [hlam_gt1] : lam ≠ 0)]
        have hQwinv : 1 < ge_Q w⁻¹ := by
          rw [hwinv_form, ge_Q_smul, ge_Q_star, hz0_Q, mul_one, inv_pow]
          have hlt1 : lam * Complex.normSq z0 < 1 := by
            calc
              lam * Complex.normSq z0 < (Complex.normSq z0)⁻¹ * Complex.normSq z0 :=
                mul_lt_mul_of_pos_right hlam_lt_inv (Complex.normSq_pos.2 hz0_ne)
              _ = 1 := inv_mul_cancel₀ (Complex.normSq_pos.2 hz0_ne).ne'
          rw [one_lt_inv₀ (sq_pos_of_pos (mul_pos (by linarith only [hlam_gt1]) (Complex.normSq_pos.2 hz0_ne)))]
          have hpos : 0 < lam * Complex.normSq z0 :=
            mul_pos (by linarith only [hlam_gt1]) (Complex.normSq_pos.2 hz0_ne)
          nlinarith only [hlt1, hpos]
        change gaussE_psi (ge_quarticToProj w (ge_annulusY w)) = p
        unfold gaussE_psi
        rw [if_neg hp22]
        dsimp only
        rw [if_neg (fun h => hQw.not_ge (by rw [← hwx]; exact h.2))]
        rw [if_neg (fun h => hQwinv.not_ge (by rw [← hwinv_eq]; exact h.2)), hwx, hYx]
        have hsqrt_Q : Real.sqrt (ge_Q w) = lam := by
          rw [show ge_Q w = lam ^ 2 by dsimp only [w]; rw [ge_Q_smul, hz0_Q, mul_one],
            Real.sqrt_sq (by linarith only [hlam_gt1])]
        have hz0_rec : (((lam⁻¹ : ℝ) : ℂ) * w) = z0 := by
          dsimp only [w]
          rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (by linarith only [hlam_gt1]), Complex.ofReal_one, one_mul]
        have htpos_back : (lam - 1) / ((Complex.normSq z0)⁻¹ - 1) = t := by
          have hden : (Complex.normSq z0)⁻¹ - 1 ≠ 0 := by linarith only [hinv_gt]
          have h1m : 1 - Complex.normSq z0 ≠ 0 := by linarith only [hz0_lt1]
          dsimp only [lam]
          field_simp [hden, (Complex.normSq_pos.2 hz0_ne).ne', h1m]
          ring
        have hYann_ne : ge_annulusY w ≠ 0 := by
          intro h0
          obtain ⟨_, _, _, _, _, _, _, _, _, hY2⟩ := ge_annulus_bounds hu ht_pos.le ht_lt1.le
          change (ge_annulusY w) ^ 2 = _ at hY2
          rw [h0, zero_pow two_ne_zero] at hY2
          rcases mul_eq_zero.1 hY2.symm with h | h
          · have heq := congrArg norm (sub_eq_zero.1 h)
            rw [norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ge_r_pos] at heq
            have : ‖w‖ = ge_r := by nlinarith only [heq, norm_nonneg w, ge_r_pos]
            linarith only [this, ge_ellB_gt_r, hwB]
          · have heq := congrArg norm (sub_eq_zero.1 h)
            rw [norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ge_R_pos] at heq
            have : ‖w‖ = ge_R := by nlinarith only [heq, norm_nonneg w, ge_R_pos]
            linarith only [this, hwR]
        have hdiv_one : (ge_annulusY w / ge_annulusY w).re = 1 := by
          rw [div_self hYann_ne]; simp
        have hc0 : ge_c0 ≠ 0 := by linarith only [ge_c0_gt_one]
        have hu_back : (⟨z0.re / ge_ellA, z0.im / ge_ellB⟩ : ℂ) = p 0 := by
          have hre_im := ge_zbnd_re_im (p 0)
          apply Complex.ext
          · change z0.re / ge_ellA = (p 0).re
            dsimp only [z0]
            rw [hre_im.1]; simp only [ge_ellA]; field_simp [ge_r_pos.ne', hc0]
          · change z0.im / ge_ellB = (p 0).im
            dsimp only [z0]
            rw [hre_im.2]; simp only [ge_ellB]; field_simp [ge_r_pos.ne', ge_s0_pos.ne']
        have hq_im : (p 1).im = Real.sqrt (1 - t ^ 2) := by
          have h1 := Complex.normSq_eq_norm_sq (p 1)
          have h2 := Complex.normSq_apply (p 1)
          rw [hq] at h1
          have hsq : (p 1).im ^ 2 = 1 - t ^ 2 := by dsimp only [t]; nlinarith only [h1, h2]
          rw [← hsq, Real.sqrt_sq hi0]
        have hq_back : (⟨-t, Real.sqrt (1 - t ^ 2)⟩ : ℂ) = p 1 :=
          Complex.ext (by dsimp only [t]; ring) hq_im.symm
        unfold ge_psiAnn
        dsimp only
        rw [hsqrt_Q, hz0_rec, htpos_back, hdiv_one, if_pos (by norm_num), hu_back, hq_back]
        funext i; fin_cases i <;> simp
      · -- Case 4: Strict Q4 (0 < (p 1).re ∧ (p 1).im < 0)
        have him_neg : (p 1).im < 0 := lt_of_not_ge hi0
        have hre_pos : 0 < (p 1).re := lt_of_not_ge fun h => hq3 ⟨h, him_neg.le⟩
        rw [hquad.2.2.2 ⟨hre_pos.le, him_neg.le⟩]
        set t : ℝ := (p 1).re
        set t' : ℝ := 1 - t
        have ht'_pos : 0 < t' := by
          have h1 := Complex.normSq_eq_norm_sq (p 1)
          have h2 := Complex.normSq_apply (p 1)
          rw [hq] at h1
          have hsq : t ^ 2 < 1 := by dsimp only [t]; nlinarith only [h1, h2, sq_pos_of_neg him_neg]
          dsimp only [t']; nlinarith only [hsq]
        have ht'_lt1 : t' < 1 := by dsimp only [t', t]; linarith only [hre_pos]
        have hus : ‖star (p 0)‖ = 1 := by simpa [norm_star] using hu
        have hzb_star : ge_zbnd (star (p 0)) = star (ge_zbnd (p 0)) := ge_zbnd_star (p 0)
        have hns_star : Complex.normSq (star (ge_zbnd (p 0))) = Complex.normSq (ge_zbnd (p 0)) :=
          Complex.normSq_conj _
        obtain ⟨hzB, _, hwB, hw_inv, _, hwR, hw0, _, _, hY2⟩ :=
          ge_annulus_bounds hus ht'_pos.le ht'_lt1.le
        set z0 := ge_zbnd (p 0)
        set lam : ℝ := (1 - t) / Complex.normSq z0 + t
        set w : ℂ := (lam : ℂ) * star z0
        have hw_eq' : (((1 - t') + t' / Complex.normSq (ge_zbnd (star (p 0))) : ℝ) : ℂ) *
            ge_zbnd (star (p 0)) = w := by
          rw [hzb_star, hns_star]
          dsimp only [w, lam, t']
          congr 1; push_cast; ring
        rw [hw_eq'] at hwB hw_inv hwR hw0 hY2
        have hz0_Q : ge_Q (star z0) = 1 := by rw [ge_Q_star]; exact ge_Q_zbnd hu
        have hz0_ne : star z0 ≠ 0 := star_ne_zero.2 (ge_zbnd_ne_zero hu)
        have hns : Complex.normSq (star z0) = ‖star z0‖ ^ 2 := Complex.normSq_eq_norm_sq _
        have hz0_lt1 : Complex.normSq (star z0) < 1 := by
          rw [hns, norm_star]
          have h1 := (ge_norm_bounds_of_Q_eq_one (ge_Q_zbnd hu)).2
          nlinarith only [h1, norm_nonneg z0]
        have hinv_gt : 1 < (Complex.normSq (star z0))⁻¹ :=
          (one_lt_inv₀ (Complex.normSq_pos.2 hz0_ne)).2 hz0_lt1
        have hlam_eq' : lam = (1 - t') + t' / Complex.normSq (star z0) := by
          dsimp only [lam, t']
          rw [show Complex.normSq (star z0) = Complex.normSq z0 from Complex.normSq_conj z0]
          ring
        have hlam_gt1 : 1 < lam := by
          rw [hlam_eq', div_eq_mul_inv]; nlinarith only [ht'_pos, hinv_gt]
        have hlam_lt_inv : lam < (Complex.normSq (star z0))⁻¹ := by
          rw [hlam_eq', div_eq_mul_inv]; nlinarith only [ht'_lt1, hinv_gt]
        have hQw : 1 < ge_Q w := by
          dsimp only [w]; rw [ge_Q_smul, hz0_Q, mul_one]; nlinarith only [hlam_gt1]
        have hw_neR : w ≠ (ge_R : ℂ) := fun h => by
          rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ge_R_pos] at hwR; linarith only [hwR]
        obtain ⟨hp22, hxR, hwx, hYx⟩ := ge_recover_wY_from_quartic (Y := -ge_annulusY w) hw_neR
        have hx_ne : (ge_R : ℂ) * (ge_quarticToProj w (-ge_annulusY w) (0, 2) /
            ge_quarticToProj w (-ge_annulusY w) (2, 2)) + 1 ≠ 0 := by
          intro h0; exact hw0 (by rw [← hwx, h0, zero_div])
        have hwinv_eq : (ge_quarticToProj w (-ge_annulusY w) (0, 2) / ge_quarticToProj w (-ge_annulusY w) (2, 2) -
            (ge_R : ℂ)) / ((ge_R : ℂ) * (ge_quarticToProj w (-ge_annulusY w) (0, 2) /
            ge_quarticToProj w (-ge_annulusY w) (2, 2)) + 1) = w⁻¹ := by
          rw [← inv_div, hwx]
        have hwinv_form : w⁻¹ = (((lam * Complex.normSq (star z0))⁻¹ : ℝ) : ℂ) * star (star z0) := by
          have hc : (Complex.normSq (star z0) : ℂ) = star z0 * star (star z0) := by
            rw [Complex.star_def, Complex.mul_conj]
          dsimp only [w]
          rw [mul_inv, Complex.ofReal_inv, Complex.ofReal_mul, mul_inv, hc]
          field_simp [hz0_ne, star_ne_zero.2 hz0_ne, star_ne_zero.2 (star_ne_zero.2 hz0_ne),
            Complex.ofReal_ne_zero.2 (by linarith only [hlam_gt1] : lam ≠ 0)]
          exact (div_self (star_ne_zero.2 hz0_ne)).symm
        have hQwinv : 1 < ge_Q w⁻¹ := by
          rw [hwinv_form, ge_Q_smul, star_involutive, ge_Q_zbnd hu, mul_one, inv_pow]
          have hlt1 : lam * Complex.normSq (star z0) < 1 := by
            calc
              lam * Complex.normSq (star z0) < (Complex.normSq (star z0))⁻¹ * Complex.normSq (star z0) :=
                mul_lt_mul_of_pos_right hlam_lt_inv (Complex.normSq_pos.2 hz0_ne)
              _ = 1 := inv_mul_cancel₀ (Complex.normSq_pos.2 hz0_ne).ne'
          rw [one_lt_inv₀ (sq_pos_of_pos (mul_pos (by linarith only [hlam_gt1]) (Complex.normSq_pos.2 hz0_ne)))]
          have hpos : 0 < lam * Complex.normSq (star z0) :=
            mul_pos (by linarith only [hlam_gt1]) (Complex.normSq_pos.2 hz0_ne)
          nlinarith only [hlt1, hpos]
        change gaussE_psi (ge_quarticToProj w (-ge_annulusY w)) = p
        unfold gaussE_psi
        rw [if_neg hp22]
        dsimp only
        rw [if_neg (fun h => hQw.not_ge (by rw [← hwx]; exact h.2))]
        rw [if_neg (fun h => hQwinv.not_ge (by rw [← hwinv_eq]; exact h.2)), hwx, hYx]
        have hsqrt_Q : Real.sqrt (ge_Q w) = lam := by
          rw [show ge_Q w = lam ^ 2 by dsimp only [w]; rw [ge_Q_smul, hz0_Q, mul_one],
            Real.sqrt_sq (by linarith only [hlam_gt1])]
        have hz0_rec : (((lam⁻¹ : ℝ) : ℂ) * w) = star z0 := by
          dsimp only [w]
          rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (by linarith only [hlam_gt1]), Complex.ofReal_one, one_mul]
        have htpos_back : (lam - 1) / ((Complex.normSq (star z0))⁻¹ - 1) = t' := by
          have hden : (Complex.normSq (star z0))⁻¹ - 1 ≠ 0 := by linarith only [hinv_gt]
          have h1m : 1 - Complex.normSq (star z0) ≠ 0 := by linarith only [hz0_lt1]
          rw [hlam_eq', div_eq_iff hden]
          ring
        have hYann_ne : ge_annulusY w ≠ 0 := by
          intro h0
          change (ge_annulusY w) ^ 2 = _ at hY2
          rw [h0, zero_pow two_ne_zero] at hY2
          rcases mul_eq_zero.1 hY2.symm with h | h
          · have heq := congrArg norm (sub_eq_zero.1 h)
            rw [norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ge_r_pos] at heq
            have : ‖w‖ = ge_r := by nlinarith only [heq, norm_nonneg w, ge_r_pos]
            linarith only [this, ge_ellB_gt_r, hwB]
          · have heq := congrArg norm (sub_eq_zero.1 h)
            rw [norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ge_R_pos] at heq
            have : ‖w‖ = ge_R := by nlinarith only [heq, norm_nonneg w, ge_R_pos]
            linarith only [this, hwR]
        have hdiv_neg : (-ge_annulusY w / ge_annulusY w).re = -1 := by
          rw [neg_div, div_self hYann_ne]; simp
        have hc0 : ge_c0 ≠ 0 := by linarith only [ge_c0_gt_one]
        have hu_back : (⟨(star z0).re / ge_ellA, -(star z0).im / ge_ellB⟩ : ℂ) = p 0 := by
          have hre_im := ge_zbnd_re_im (p 0)
          apply Complex.ext
          · change (star z0).re / ge_ellA = (p 0).re
            rw [ge_star_re]
            dsimp only [z0]
            rw [hre_im.1]; simp only [ge_ellA]; field_simp [ge_r_pos.ne', hc0]
          · change -(star z0).im / ge_ellB = (p 0).im
            rw [ge_star_im, neg_neg]
            dsimp only [z0]
            rw [hre_im.2]; simp only [ge_ellB]; field_simp [ge_r_pos.ne', ge_s0_pos.ne']
        have hq_im : (p 1).im = -Real.sqrt (1 - t ^ 2) := by
          have h1 := Complex.normSq_eq_norm_sq (p 1)
          have h2 := Complex.normSq_apply (p 1)
          rw [hq] at h1
          have hsq : (-(p 1).im) ^ 2 = 1 - t ^ 2 := by dsimp only [t]; nlinarith only [h1, h2]
          rw [← hsq, Real.sqrt_sq (by linarith only [him_neg])]; ring
        have hq_back : (⟨1 - t', -Real.sqrt (1 - (1 - t') ^ 2)⟩ : ℂ) = p 1 := by
          have h1t : 1 - t' = t := by dsimp only [t']; ring
          rw [h1t]
          exact Complex.ext rfl hq_im.symm
        unfold ge_psiAnn
        dsimp only
        rw [hsqrt_Q, hz0_rec, htpos_back, hdiv_neg, if_neg (by norm_num), hu_back, hq_back]
        funext i; fin_cases i <;> simp

theorem gaussE_isCompact_segreT2 : IsCompact segreT2 := by
  have heq : segreT2 = Set.pi Set.univ (fun _ : Fin 2 => Metric.sphere (0 : ℂ) 1) := by
    ext p
    simp [segreT2]
  rw [heq]
  exact isCompact_univ_pi fun _ => isCompact_sphere 0 1

theorem gaussE_psi_continuousOn : ContinuousOn gaussE_psi gaussE := by
  have : CompactSpace ↥segreT2 := isCompact_iff_compactSpace.1 gaussE_isCompact_segreT2
  let e : ↥segreT2 ≃ ↥gaussE :=
    { toFun := fun p => ⟨gaussE_phi p.1, gaussE_phi_mapsTo p.2⟩
      invFun := fun P => ⟨gaussE_psi P.1, gaussE_psi_mapsTo P.2⟩
      left_inv := fun p => Subtype.ext (gaussE_psi_phi p.2)
      right_inv := fun P => Subtype.ext (gaussE_phi_psi P.2) }
  have he : Continuous e :=
    (continuousOn_iff_continuous_domRestrict.1 gaussE_phi_continuousOn).subtype_mk _
  let h := he.homeoOfEquivCompactToT2
  exact continuousOn_iff_continuous_domRestrict.2
    (continuous_subtype_val.comp h.symm.continuous)

end GaussianEHomeo


/-! ## Segre products of smooth projective varieties are smooth projective (Claude)

`segreProd_smoothProj`: if `C₁ ⊆ HSpace a`, `C₂ ⊆ HSpace b` are smooth projective of complex
dimensions `d₁`, `d₂`, then so is the Segre product `segreProd C₁ C₂ ⊆ HSpace (a*b+a+b)`, of dimension
`d₁ + d₂`. Equations: the `2×2` minors of the coordinate matrix plus the equations of each factor
applied to every column and every row (`segreProd_projAlg`). Charts: products of charts, with inverse
read off through the partial traces. -/

section SegreProjAlg

open MvPolynomial

variable {a b : ℕ}

lemma segreVec_idx (z : Fin (a + 1) → ℂ) (w : Fin (b + 1) → ℂ) (i : Fin (a + 1)) (j : Fin (b + 1)) :
    segreVec z w (segreIdx a b (i, j)) = z i * w j := by
  simp [segreVec]

lemma segreVec_ne_zero {z : Fin (a + 1) → ℂ} {w : Fin (b + 1) → ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    segreVec z w ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hz
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hw
  intro h
  have := congrFun h (segreIdx a b (i, j))
  rw [segreVec_idx] at this
  exact mul_ne_zero hi hj this

/-- A `2×2` minor of the coordinate matrix. -/
noncomputable def segreMinor (q : (Fin (a + 1) × Fin (b + 1)) × (Fin (a + 1) × Fin (b + 1))) :
    MvPolynomial (Fin (a * b + a + b + 1)) ℂ :=
  X (segreIdx a b (q.1.1, q.1.2)) * X (segreIdx a b (q.2.1, q.2.2)) -
    X (segreIdx a b (q.1.1, q.2.2)) * X (segreIdx a b (q.2.1, q.1.2))

/-- The equations of the Segre product. -/
def segreEqs (E₁ : Set (MvPolynomial (Fin (a + 1)) ℂ)) (E₂ : Set (MvPolynomial (Fin (b + 1)) ℂ)) :
    Set (MvPolynomial (Fin (a * b + a + b + 1)) ℂ) :=
  {p | (∃ q, p = segreMinor q) ∨
    (∃ f ∈ E₁, ∃ j : Fin (b + 1), p = rename (fun i => segreIdx a b (i, j)) f) ∨
    (∃ g ∈ E₂, ∃ i : Fin (a + 1), p = rename (fun j => segreIdx a b (i, j)) g)}

/-- A nonzero vector all of whose `2×2` minors vanish is a tensor product of nonzero vectors. -/
lemma segre_rank_one {Z : Fin (a * b + a + b + 1) → ℂ} (hZ : Z ≠ 0)
    (hm : ∀ q, eval Z (segreMinor q) = 0) :
    ∃ z w, z ≠ 0 ∧ w ≠ 0 ∧ Z = segreVec z w := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hZ
  set p := (segreIdx a b).symm k with hp
  have hk' : Z (segreIdx a b (p.1, p.2)) ≠ 0 := by simpa [hp] using hk
  let c := Z (segreIdx a b (p.1, p.2))
  refine ⟨fun i => Z (segreIdx a b (i, p.2)), fun j => Z (segreIdx a b (p.1, j)) / c, ?_, ?_, ?_⟩
  · exact Function.ne_iff.2 ⟨p.1, hk'⟩
  · refine Function.ne_iff.2 ⟨p.2, ?_⟩
    simp only [Pi.zero_apply]
    exact div_ne_zero hk' hk'
  · funext m
    obtain ⟨⟨i, j⟩, rfl⟩ := (segreIdx a b).surjective m
    rw [segreVec_idx]
    have h := hm ((i, j), (p.1, p.2))
    simp only [segreMinor, map_sub, map_mul, eval_X] at h
    have hc : c ≠ 0 := hk'
    rw [mul_div_assoc', eq_div_iff hc]
    linear_combination h

lemma segreVec_comp_col (z : Fin (a + 1) → ℂ) (w : Fin (b + 1) → ℂ) (j : Fin (b + 1)) :
    (segreVec z w ∘ fun i => segreIdx a b (i, j)) = w j • z := by
  funext i; simp [segreVec_idx, mul_comm]

lemma segreVec_comp_row (z : Fin (a + 1) → ℂ) (w : Fin (b + 1) → ℂ) (i : Fin (a + 1)) :
    (segreVec z w ∘ fun j => segreIdx a b (i, j)) = z i • w := by
  funext j; simp [segreVec_idx]

/-- The Segre product of projective algebraic sets is projective algebraic. -/
theorem segreProd_projAlg {C₁ : Set (HSpace a)} {C₂ : Set (HSpace b)} (h₁ : ProjAlg a C₁)
    (h₂ : ProjAlg b C₂) : ProjAlg (a * b + a + b) (segreProd C₁ C₂) := by
  obtain ⟨E₁, hE₁, hm₁⟩ := h₁
  obtain ⟨E₂, hE₂, hm₂⟩ := h₂
  refine ⟨segreEqs E₁ E₂, ?_, ?_⟩
  · rintro p (⟨q, rfl⟩ | ⟨f, hf, j, rfl⟩ | ⟨g, hg, i, rfl⟩)
    · refine ⟨2, ?_⟩
      exact ((isHomogeneous_X ℂ _).mul (isHomogeneous_X ℂ _)).sub
        ((isHomogeneous_X ℂ _).mul (isHomogeneous_X ℂ _))
    · obtain ⟨e, he⟩ := hE₁ f hf
      exact ⟨e, he.rename_isHomogeneous⟩
    · obtain ⟨e, he⟩ := hE₂ g hg
      exact ⟨e, he.rename_isHomogeneous⟩
  intro x
  constructor
  · rintro ⟨P, hP, Q, hQ, rfl⟩
    obtain ⟨z, hz, rfl, hzf⟩ := (hm₁ P).1 hP
    obtain ⟨w, hw, rfl, hwf⟩ := (hm₂ Q).1 hQ
    refine ⟨segreVec z w, segreVec_ne_zero hz hw, (segre_projPt z w).symm, ?_⟩
    rintro p (⟨q, rfl⟩ | ⟨f, hf, j, rfl⟩ | ⟨g, hg, i, rfl⟩)
    · simp only [segreMinor, map_sub, map_mul, eval_X, segreVec_idx]
      ring
    · obtain ⟨e, he⟩ := hE₁ f hf
      rw [eval_rename, segreVec_comp_col, ret_eval_smul_of_isHomogeneous he, hzf f hf, mul_zero]
    · obtain ⟨e, he⟩ := hE₂ g hg
      rw [eval_rename, segreVec_comp_row, ret_eval_smul_of_isHomogeneous he, hwf g hg, mul_zero]
  · rintro ⟨Z, hZ, rfl, hZf⟩
    obtain ⟨z, w, hz, hw, rfl⟩ := segre_rank_one hZ fun q => hZf _ (Or.inl ⟨q, rfl⟩)
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hw
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hz
    refine ⟨projPt z, (hm₁ _).2 ⟨z, hz, rfl, fun f hf => ?_⟩, projPt w,
      (hm₂ _).2 ⟨w, hw, rfl, fun g hg => ?_⟩, segre_projPt z w⟩
    · obtain ⟨e, he⟩ := hE₁ f hf
      have h0 := hZf _ (Or.inr (Or.inl ⟨f, hf, j, rfl⟩))
      rw [eval_rename, segreVec_comp_col, ret_eval_smul_of_isHomogeneous he] at h0
      exact (mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ hj)
    · obtain ⟨e, he⟩ := hE₂ g hg
      have h0 := hZf _ (Or.inr (Or.inr ⟨g, hg, i, rfl⟩))
      rw [eval_rename, segreVec_comp_row, ret_eval_smul_of_isHomogeneous he] at h0
      exact (mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ hi)

end SegreProjAlg

section SegreSmoothProj

variable {a b d₁ d₂ : ℕ}

lemma segreProd_isConnected {C₁ : Set (HSpace a)} {C₂ : Set (HSpace b)} (h₁ : IsConnected C₁)
    (h₂ : IsConnected C₂) : IsConnected (segreProd C₁ C₂) := by
  rw [segreProd, ← Set.image_prod]
  exact (h₁.prod h₂).image _ (contDiff_segre 0).continuous.continuousOn

lemma hTr_of_projAlg {n : ℕ} {C : Set (HSpace n)} (hC : ProjAlg n C) {P : HSpace n} (hP : P ∈ C) :
    hTr P = 1 := by
  obtain ⟨E, -, hm⟩ := hC
  obtain ⟨z, hz, rfl, -⟩ := (hm P).1 hP
  exact hTr_projPt hz

lemma segrePr1_segre_of_tr {P : HSpace a} {Q : HSpace b} (hQ : hTr Q = 1) :
    segrePr1 (segre P Q) = P := by rw [segrePr1_segre, hQ, one_smul]

lemma segrePr2_segre_of_tr {P : HSpace a} {Q : HSpace b} (hP : hTr P = 1) :
    segrePr2 (segre P Q) = Q := by rw [segrePr2_segre, hP, one_smul]

/-- Splitting chart coordinates `Fin (d₁ + d₂) → ℂ` into two blocks, as linear maps. -/
noncomputable def chartLL (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ] :
    (Fin (d₁ + d₂) → ℂ) →L[𝕜] (Fin d₁ → ℂ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.castAdd d₂ i)

noncomputable def chartRL (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ] :
    (Fin (d₁ + d₂) → ℂ) →L[𝕜] (Fin d₂ → ℂ) :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (Fin.natAdd d₁ j)

/-- The block coordinates. -/
def chartL (u : Fin (d₁ + d₂) → ℂ) : Fin d₁ → ℂ := fun i => u (Fin.castAdd d₂ i)
def chartR (u : Fin (d₁ + d₂) → ℂ) : Fin d₂ → ℂ := fun j => u (Fin.natAdd d₁ j)

lemma chartLL_apply (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    (u : Fin (d₁ + d₂) → ℂ) : chartLL (d₂ := d₂) 𝕜 u = chartL u := rfl

lemma chartRL_apply (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    (u : Fin (d₁ + d₂) → ℂ) : chartRL (d₁ := d₁) 𝕜 u = chartR u := rfl

lemma chartL_append (v : Fin d₁ → ℂ) (w : Fin d₂ → ℂ) : chartL (Fin.append v w) = v := by
  funext i; simp [chartL]

lemma chartR_append (v : Fin d₁ → ℂ) (w : Fin d₂ → ℂ) : chartR (Fin.append v w) = w := by
  funext j; simp [chartR]

lemma append_chartL_chartR (u : Fin (d₁ + d₂) → ℂ) : Fin.append (chartL u) (chartR u) = u :=
  Fin.append_castAdd_natAdd

lemma continuous_append₂ :
    Continuous (fun p : (Fin d₁ → ℂ) × (Fin d₂ → ℂ) => Fin.append p.1 p.2) := by
  refine continuous_pi fun k => ?_
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · simp only [Fin.append_left]; exact (continuous_apply i).comp continuous_fst
  · simp only [Fin.append_right]; exact (continuous_apply j).comp continuous_snd

/-- The product of two lifts. -/
noncomputable def segreLift (g₁ : HChartSpace d₁ → (Fin (a + 1) → ℂ))
    (g₂ : HChartSpace d₂ → (Fin (b + 1) → ℂ)) : HChartSpace (d₁ + d₂) → (Fin (a * b + a + b + 1) → ℂ) :=
  fun u => segreVec (g₁ (chartL u)) (g₂ (chartR u))

lemma segreLift_differentiableAt {g₁ : HChartSpace d₁ → (Fin (a + 1) → ℂ)}
    {g₂ : HChartSpace d₂ → (Fin (b + 1) → ℂ)} {u : HChartSpace (d₁ + d₂)}
    (h₁ : DifferentiableAt ℂ g₁ (chartL u)) (h₂ : DifferentiableAt ℂ g₂ (chartR u)) :
    DifferentiableAt ℂ (segreLift g₁ g₂) u := by
  have hL : DifferentiableAt ℂ (fun t : HChartSpace (d₁ + d₂) => g₁ (chartL t)) u :=
    h₁.comp u (chartLL (d₂ := d₂) ℂ).differentiableAt
  have hR : DifferentiableAt ℂ (fun t : HChartSpace (d₁ + d₂) => g₂ (chartR t)) u :=
    h₂.comp u (chartRL (d₁ := d₁) ℂ).differentiableAt
  refine differentiableAt_pi.2 fun k => ?_
  exact (differentiableAt_pi.1 hL _).mul (differentiableAt_pi.1 hR _)

lemma eq_zero_of_chartL_chartR {v : Fin (d₁ + d₂) → ℂ} (h₁ : chartL v = 0) (h₂ : chartR v = 0) :
    v = 0 := by
  funext k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · exact congrFun h₁ i
  · exact congrFun h₂ j

/-- The Segre product of smooth projective varieties of dimensions `d₁`, `d₂` is smooth projective
of dimension `d₁ + d₂`. -/
theorem segreProd_smoothProj {C₁ : Set (HSpace a)} {C₂ : Set (HSpace b)}
    (h₁ : SmoothProj a d₁ C₁) (h₂ : SmoothProj b d₂ C₂) :
    SmoothProj (a * b + a + b) (d₁ + d₂) (segreProd C₁ C₂) := by
  obtain ⟨hA₁, hC₁, hch₁⟩ := h₁
  obtain ⟨hA₂, hC₂, hch₂⟩ := h₂
  refine ⟨segreProd_projAlg hA₁ hA₂, segreProd_isConnected hC₁ hC₂, ?_⟩
  rintro _ ⟨P, hP, Q, hQ, rfl⟩
  obtain ⟨U₁, V₁, g₁, k₁, ⟨hU₁, hg₁, hg₁X⟩, hV₁, hPV, himg₁, hk₁c, hk₁l, hinj₁⟩ := hch₁ P hP
  obtain ⟨U₂, V₂, g₂, k₂, ⟨hU₂, hg₂, hg₂X⟩, hV₂, hQV, himg₂, hk₂c, hk₂l, hinj₂⟩ := hch₂ Q hQ
  have tr₁ : ∀ P' ∈ C₁, hTr P' = 1 := fun _ h => hTr_of_projAlg hA₁ h
  have tr₂ : ∀ Q' ∈ C₂, hTr Q' = 1 := fun _ h => hTr_of_projAlg hA₂ h
  have hproj : ∀ u, projPt (segreLift g₁ g₂ u) =
      segre (projPt (g₁ (chartL u))) (projPt (g₂ (chartR u))) := fun u => (segre_projPt _ _).symm
  have hUo : IsOpen (chartL ⁻¹' U₁ ∩ chartR ⁻¹' U₂ : Set (HChartSpace (d₁ + d₂))) :=
    (hU₁.preimage (chartLL (d₂ := d₂) ℂ).continuous).inter
      (hU₂.preimage (chartRL (d₁ := d₁) ℂ).continuous)
  have hgd : ∀ u ∈ (chartL ⁻¹' U₁ ∩ chartR ⁻¹' U₂ : Set (HChartSpace (d₁ + d₂))),
      DifferentiableAt ℂ (segreLift g₁ g₂) u := fun u hu =>
    segreLift_differentiableAt ((hg₁ _ hu.1).differentiableAt (hU₁.mem_nhds hu.1))
      ((hg₂ _ hu.2).differentiableAt (hU₂.mem_nhds hu.2))
  refine ⟨chartL ⁻¹' U₁ ∩ chartR ⁻¹' U₂, segrePr1 ⁻¹' V₁ ∩ segrePr2 ⁻¹' V₂, segreLift g₁ g₂,
    fun S => Fin.append (k₁ (segrePr1 S)) (k₂ (segrePr2 S)), ⟨hUo, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun u hu => (hgd u hu).differentiableWithinAt
  · intro u hu
    refine ⟨segreVec_ne_zero (hg₁X _ hu.1).1 (hg₂X _ hu.2).1, ?_⟩
    rw [hproj]
    exact ⟨_, (hg₁X _ hu.1).2, _, (hg₂X _ hu.2).2, rfl⟩
  · exact (hV₁.preimage (contDiff_segrePr1 0).continuous).inter
      (hV₂.preimage (contDiff_segrePr2 0).continuous)
  · refine ⟨?_, ?_⟩
    · show segrePr1 (segre P Q) ∈ V₁
      rw [segrePr1_segre_of_tr (tr₂ Q hQ)]; exact hPV
    · show segrePr2 (segre P Q) ∈ V₂
      rw [segrePr2_segre_of_tr (tr₁ P hP)]; exact hQV
  · ext S
    constructor
    · rintro ⟨u, hu, rfl⟩
      have m₁ : projPt (g₁ (chartL u)) ∈ C₁ ∩ V₁ := himg₁ ▸ ⟨_, hu.1, rfl⟩
      have m₂ : projPt (g₂ (chartR u)) ∈ C₂ ∩ V₂ := himg₂ ▸ ⟨_, hu.2, rfl⟩
      simp only
      rw [hproj]
      refine ⟨⟨_, m₁.1, _, m₂.1, rfl⟩, ?_, ?_⟩
      · show segrePr1 _ ∈ V₁
        rw [segrePr1_segre_of_tr (tr₂ _ m₂.1)]; exact m₁.2
      · show segrePr2 _ ∈ V₂
        rw [segrePr2_segre_of_tr (tr₁ _ m₁.1)]; exact m₂.2
    · rintro ⟨⟨P', hP', Q', hQ', rfl⟩, hS₁, hS₂⟩
      have hP'V : P' ∈ V₁ := by
        have h := hS₁; simp only [Set.mem_preimage] at h
        rwa [segrePr1_segre_of_tr (tr₂ _ hQ')] at h
      have hQ'V : Q' ∈ V₂ := by
        have h := hS₂; simp only [Set.mem_preimage] at h
        rwa [segrePr2_segre_of_tr (tr₁ _ hP')] at h
      obtain ⟨u₁, hu₁, e₁⟩ : P' ∈ (fun u => projPt (g₁ u)) '' U₁ := himg₁ ▸ ⟨hP', hP'V⟩
      obtain ⟨u₂, hu₂, e₂⟩ : Q' ∈ (fun u => projPt (g₂ u)) '' U₂ := himg₂ ▸ ⟨hQ', hQ'V⟩
      refine ⟨Fin.append u₁ u₂, ⟨?_, ?_⟩, ?_⟩
      · show chartL (Fin.append u₁ u₂) ∈ U₁
        rw [chartL_append]; exact hu₁
      · show chartR (Fin.append u₁ u₂) ∈ U₂
        rw [chartR_append]; exact hu₂
      · simp only at e₁ e₂ ⊢
        rw [hproj, chartL_append, chartR_append, e₁, e₂]
  · have m₁ : Set.MapsTo segrePr1 (segreProd C₁ C₂ ∩ (segrePr1 ⁻¹' V₁ ∩ segrePr2 ⁻¹' V₂))
        (C₁ ∩ V₁) := by
      rintro _ ⟨⟨P', hP', Q', hQ', rfl⟩, h, -⟩
      have h' : segrePr1 (segre P' Q') ∈ V₁ := h
      rw [segrePr1_segre_of_tr (tr₂ _ hQ')] at h' ⊢
      exact ⟨hP', h'⟩
    have m₂ : Set.MapsTo segrePr2 (segreProd C₁ C₂ ∩ (segrePr1 ⁻¹' V₁ ∩ segrePr2 ⁻¹' V₂))
        (C₂ ∩ V₂) := by
      rintro _ ⟨⟨P', hP', Q', hQ', rfl⟩, -, h⟩
      have h' : segrePr2 (segre P' Q') ∈ V₂ := h
      rw [segrePr2_segre_of_tr (tr₁ _ hP')] at h' ⊢
      exact ⟨hQ', h'⟩
    exact continuous_append₂.comp_continuousOn
      ((hk₁c.comp (contDiff_segrePr1 0).continuous.continuousOn m₁).prodMk
        (hk₂c.comp (contDiff_segrePr2 0).continuous.continuousOn m₂))
  · intro u hu
    simp only
    rw [hproj, segrePr1_segre_of_tr (hTr_projPt (hg₂X _ hu.2).1),
      segrePr2_segre_of_tr (hTr_projPt (hg₁X _ hu.1).1), hk₁l _ hu.1, hk₂l _ hu.2,
      append_chartL_chartR]
  · intro u hu
    have hF : DifferentiableAt ℝ (fun t => projPt (segreLift g₁ g₂ t)) u :=
      DifferentiableAt.comp (g := projPt (n := a * b + a + b)) u
        (projPt_differentiableAt_gen (segreVec_ne_zero (hg₁X _ hu.1).1 (hg₂X _ hu.2).1))
        ((hgd u hu).restrictScalars ℝ)
    have hF₁ : DifferentiableAt ℝ (fun t => projPt (g₁ t)) (chartL u) :=
      DifferentiableAt.comp (g := projPt (n := a)) _ (projPt_differentiableAt_gen (hg₁X _ hu.1).1)
        (((hg₁ _ hu.1).differentiableAt (hU₁.mem_nhds hu.1)).restrictScalars ℝ)
    have hF₂ : DifferentiableAt ℝ (fun t => projPt (g₂ t)) (chartR u) :=
      DifferentiableAt.comp (g := projPt (n := b)) _ (projPt_differentiableAt_gen (hg₂X _ hu.2).1)
        (((hg₂ _ hu.2).differentiableAt (hU₂.mem_nhds hu.2)).restrictScalars ℝ)
    have ev₁ : (fun t => segrePr1 (projPt (segreLift g₁ g₂ t))) =ᶠ[nhds u]
        (fun t => projPt (g₁ (chartLL (d₂ := d₂) ℝ t))) := by
      filter_upwards [hUo.mem_nhds hu] with t ht
      rw [hproj, segrePr1_segre_of_tr (hTr_projPt (hg₂X _ ht.2).1)]; rfl
    have ev₂ : (fun t => segrePr2 (projPt (segreLift g₁ g₂ t))) =ᶠ[nhds u]
        (fun t => projPt (g₂ (chartRL (d₁ := d₁) ℝ t))) := by
      filter_upwards [hUo.mem_nhds hu] with t ht
      rw [hproj, segrePr2_segre_of_tr (hTr_projPt (hg₁X _ ht.1).1)]; rfl
    have hP1 : DifferentiableAt ℝ (segrePr1 (a := a) (b := b)) (projPt (segreLift g₁ g₂ u)) :=
      (contDiff_segrePr1 1).differentiable (by norm_num) _
    have hP2 : DifferentiableAt ℝ (segrePr2 (a := a) (b := b)) (projPt (segreLift g₁ g₂ u)) :=
      (contDiff_segrePr2 1).differentiable (by norm_num) _
    have e₁ : fderiv ℝ (fun t => segrePr1 (projPt (segreLift g₁ g₂ t))) u =
        fderiv ℝ (fun t => projPt (g₁ (chartLL (d₂ := d₂) ℝ t))) u := ev₁.fderiv_eq
    have e₂ : fderiv ℝ (fun t => segrePr2 (projPt (segreLift g₁ g₂ t))) u =
        fderiv ℝ (fun t => projPt (g₂ (chartRL (d₁ := d₁) ℝ t))) u := ev₂.fderiv_eq
    rw [show (fun t => segrePr1 (projPt (segreLift g₁ g₂ t))) =
        segrePr1 ∘ (fun t => projPt (segreLift g₁ g₂ t)) from rfl, fderiv_comp u hP1 hF,
      show (fun t => projPt (g₁ (chartLL (d₂ := d₂) ℝ t))) =
        (fun t => projPt (g₁ t)) ∘ (chartLL (d₂ := d₂) ℝ) from rfl,
      fderiv_comp (g := fun t => projPt (g₁ t)) (f := ⇑(chartLL (d₂ := d₂) ℝ)) u
        (hF₁ : DifferentiableAt ℝ _ (chartLL (d₂ := d₂) ℝ u)) (chartLL ℝ).differentiableAt,
      (chartLL ℝ).fderiv] at e₁
    rw [show (fun t => segrePr2 (projPt (segreLift g₁ g₂ t))) =
        segrePr2 ∘ (fun t => projPt (segreLift g₁ g₂ t)) from rfl, fderiv_comp u hP2 hF,
      show (fun t => projPt (g₂ (chartRL (d₁ := d₁) ℝ t))) =
        (fun t => projPt (g₂ t)) ∘ (chartRL (d₁ := d₁) ℝ) from rfl,
      fderiv_comp (g := fun t => projPt (g₂ t)) (f := ⇑(chartRL (d₁ := d₁) ℝ)) u
        (hF₂ : DifferentiableAt ℝ _ (chartRL (d₁ := d₁) ℝ u)) (chartRL ℝ).differentiableAt,
      (chartRL ℝ).fderiv] at e₂
    rw [injective_iff_map_eq_zero]
    intro v hv
    have h₁ := congrArg (fun T : HChartSpace (d₁ + d₂) →L[ℝ] HSpace a => T v) e₁
    have h₂ := congrArg (fun T : HChartSpace (d₁ + d₂) →L[ℝ] HSpace b => T v) e₂
    simp only [ContinuousLinearMap.comp_apply, hv, map_zero] at h₁ h₂
    refine eq_zero_of_chartL_chartR ?_ ?_
    · exact hinj₁ _ hu.1 (by rw [map_zero]; exact h₁.symm)
    · exact hinj₂ _ hu.2 (by rw [map_zero]; exact h₂.symm)

end SegreSmoothProj

/-! ### `E₁ × E₂` from factor homeomorphisms (combines with Agy's `torus_offDiagonal_period_eq_of_homeo`) -/

section SegreHomeo

variable {a b d₁ d₂ : ℕ} {C₁ : Set (HSpace a)} {C₂ : Set (HSpace b)}
  {φ₁ : (Fin 2 → ℂ) → HSpace a} {φ₂ : (Fin 2 → ℂ) → HSpace b}
  {ψ₁ : HSpace a → (Fin 2 → ℂ)} {ψ₂ : HSpace b → (Fin 2 → ℂ)}

lemma segreProdPhi_continuousOn (hφ₁ : ContinuousOn φ₁ segreT2) (hφ₂ : ContinuousOn φ₂ segreT2) :
    ContinuousOn (segreProdPhi φ₁ φ₂) t4_T4 :=
  (contDiff_segre 0).continuous.comp_continuousOn
    ((hφ₁.comp (contDiff_t4L 0).continuous.continuousOn fun _ hu => t4L_mem hu).prodMk
      (hφ₂.comp (contDiff_t4R 0).continuous.continuousOn fun _ hu => t4R_mem hu))

lemma segreProdPsi_continuousOn (htr₁ : ∀ P ∈ C₁, hTr P = 1) (htr₂ : ∀ Q ∈ C₂, hTr Q = 1)
    (hψ₁ : ContinuousOn ψ₁ C₁) (hψ₂ : ContinuousOn ψ₂ C₂) :
    ContinuousOn (segreProdPsi ψ₁ ψ₂) (segreProd C₁ C₂) := by
  have m₁ : Set.MapsTo segrePr1 (segreProd C₁ C₂) C₁ := by
    rintro _ ⟨P, hP, Q, hQ, rfl⟩
    rw [segrePr1_segre_of_tr (htr₂ Q hQ)]; exact hP
  have m₂ : Set.MapsTo segrePr2 (segreProd C₁ C₂) C₂ := by
    rintro _ ⟨P, hP, Q, hQ, rfl⟩
    rw [segrePr2_segre_of_tr (htr₁ P hP)]; exact hQ
  exact (contDiff_t4Join 0).continuous.comp_continuousOn
    ((hψ₁.comp (contDiff_segrePr1 0).continuous.continuousOn m₁).prodMk
      (hψ₂.comp (contDiff_segrePr2 0).continuous.continuousOn m₂))

/-- `E₁ × E₂` from homeomorphisms `T² ≅ Eᵢ` of smooth projective curves (or any smooth projective
`Cᵢ`): six smooth 2-cycles on the Segre product, each homologous to a product torus image, span the
periods of every smooth 2-cycle against every `OffDiagonalTest` form. No smoothness of `φᵢ`, `ψᵢ`. -/
theorem segreProd_offDiagonal_period_eq_of_homeo
    (h₁ : SmoothProj a d₁ C₁) (h₂ : SmoothProj b d₂ C₂)
    (hφ₁ : ContinuousOn φ₁ segreT2) (hφ₂ : ContinuousOn φ₂ segreT2)
    (hψ₁ : ContinuousOn ψ₁ C₁) (hψ₂ : ContinuousOn ψ₂ C₂)
    (hm₁ : Set.MapsTo φ₁ segreT2 C₁) (hm₂ : Set.MapsTo φ₂ segreT2 C₂)
    (hn₁ : Set.MapsTo ψ₁ C₁ segreT2) (hn₂ : Set.MapsTo ψ₂ C₂ segreT2)
    (hφψ₁ : ∀ P ∈ C₁, φ₁ (ψ₁ P) = P) (hφψ₂ : ∀ Q ∈ C₂, φ₂ (ψ₂ Q) = Q) :
    ∃ C : Fin 4 → Fin 4 → Chain (2 * 1) (HSpace (a * b + a + b)),
      (∀ i j, ChainIn (segreProd C₁ C₂) (C i j) ∧ IsSmoothChain (C i j) ∧
        boundary 1 (C i j) = 0 ∧
        ∃ H : Chain 3 (HSpace (a * b + a + b)), ChainIn (segreProd C₁ C₂) H ∧
          boundary 2 H = pushChainOn t4_T4 (segreProdPhi φ₁ φ₂)
            (segreProdPhi_continuousOn hφ₁ hφ₂) (t4_torusCycle i j) - C i j) ∧
      ∀ {c : Chain (2 * 1) (HSpace (a * b + a + b))}, ChainIn (segreProd C₁ C₂) c →
        IsSmoothChain c → boundary 1 c = 0 →
        ∃ q : Fin 4 → Fin 4 → ℚ, ∀ ω : AmbientForm (HSpace (a * b + a + b)) (2 * 1),
          OffDiagonalTest (segreProd C₁ C₂) (d₁ + d₂) 1 ω →
            period ω c = ∑ i : Fin 4, ∑ j : Fin 4,
              if i < j then (q i j : ℂ) * period ω (C i j) else 0 := by
  have htr₁ : ∀ P ∈ C₁, hTr P = 1 := fun _ h => hTr_of_projAlg h₁.1 h
  have htr₂ : ∀ Q ∈ C₂, hTr Q = 1 := fun _ h => hTr_of_projAlg h₂.1 h
  obtain ⟨hA, hB, hC⟩ := segreProd_maps hm₁ hm₂ hn₁ hn₂ hφψ₁ hφψ₂ htr₁ htr₂
  exact torus_offDiagonal_period_eq_of_homeo (segreProd_smoothProj h₁ h₂)
    (segreProdPhi_continuousOn hφ₁ hφ₂) hA (segreProdPsi_continuousOn htr₁ htr₂ hψ₁ hψ₂)
    (fun S hS => hB S hS) hC

end SegreHomeo


/-! ## The Gaussian cubic `y² z = x³ - x z²` is smooth projective (Claude)

`cmE` is the same set as `gaussE` in `gaussian_e_homeo_section.lean` (identical definition; restated here
because that file is not yet in the stack). `cmE_smoothProj_of_isConnected`: `ProjAlg` plus a holomorphic
chart at every point (affine points with `y ≠ 0`: `y` a local square-root branch of `x³ - x`; the three
points with `y = 0`: `x` a local inverse of `x³ - x` in `y²`; the point at infinity: in the chart `y = 1`,
`z = 2x³ / (1 + √(1 + 4x⁴))`). Connectedness is a separate, purely topological input
(`cmE_isConnected_of_surj`: any continuous surjection from the 2-torus, e.g. Agy's A2a homeomorphism). -/

section CMCurve

open MvPolynomial

/-- The Gaussian (CM by `ℤ[i]`) elliptic curve `y² z = x³ - x z²` in `CP²`. -/
def cmE : Set (HSpace 2) :=
  { P | ∃ z : Fin 3 → ℂ, z ≠ 0 ∧ projPt z = P ∧ (z 1) ^ 2 * z 2 = (z 0) ^ 3 - z 0 * (z 2) ^ 2 }

/-- Its defining cubic form. -/
noncomputable def cmPoly : MvPolynomial (Fin 3) ℂ :=
  X 1 ^ 2 * X 2 - (X 0 ^ 3 - X 0 * X 2 ^ 2)

lemma cmE_projAlg : ProjAlg 2 cmE := by
  refine ⟨{cmPoly}, ?_, ?_⟩
  · rintro f rfl
    refine ⟨3, ?_⟩
    unfold cmPoly
    refine (((isHomogeneous_X_pow 1 2).mul (isHomogeneous_X ℂ 2))).sub
      ((isHomogeneous_X_pow 0 3).sub ((isHomogeneous_X ℂ 0).mul (isHomogeneous_X_pow 2 2)))
  · intro P
    constructor
    · rintro ⟨z, hz, hP, he⟩
      refine ⟨z, hz, hP, ?_⟩
      rintro f rfl
      simp only [cmPoly, map_sub, map_mul, map_pow, eval_X]
      rw [he]; ring
    · rintro ⟨z, hz, hP, he⟩
      refine ⟨z, hz, hP, ?_⟩
      have := he cmPoly rfl
      simp only [cmPoly, map_sub, map_mul, map_pow, eval_X] at this
      exact sub_eq_zero.1 this

/-- Local holomorphic inverse of a `C¹` entire function at a point of nonzero derivative, with the
source inside a prescribed open neighbourhood. -/
lemma cm_localInv {f f' : ℂ → ℂ} (hf : ∀ x, HasStrictDerivAt f (f' x) x) (hc : Continuous f')
    {a : ℂ} (ha : f' a ≠ 0) {O : Set ℂ} (hO : IsOpen O) (haO : a ∈ O) :
    ∃ (S T : Set ℂ) (σ : ℂ → ℂ), IsOpen S ∧ IsOpen T ∧ a ∈ S ∧ S ⊆ O ∧
      (∀ x ∈ S, f x ∈ T ∧ σ (f x) = x) ∧ (∀ w ∈ T, σ w ∈ S ∧ f (σ w) = w) ∧
      DifferentiableOn ℂ σ T := by
  let PH := ((hf a).hasStrictFDerivAt_equiv ha).toOpenPartialHomeomorph f
  have hcoe : (PH : ℂ → ℂ) = f := rfl
  let S := PH.source ∩ (O ∩ {x | f' x ≠ 0})
  have hS : IsOpen S := PH.open_source.inter (hO.inter (isOpen_ne_fun hc continuous_const))
  refine ⟨S, PH.target ∩ PH.symm ⁻¹' S, PH.symm, hS, PH.isOpen_inter_preimage_symm hS,
    ⟨((hf a).hasStrictFDerivAt_equiv ha).mem_toOpenPartialHomeomorph_source, haO, ha⟩,
    fun x hx => hx.2.1, ?_, ?_, ?_⟩
  · intro x hx
    have hx' : PH.symm (PH x) = x := PH.left_inv hx.1
    refine ⟨⟨PH.map_source hx.1, ?_⟩, ?_⟩
    · show PH.symm (PH x) ∈ S
      rw [hx']; exact hx
    · rw [← hcoe]; exact hx'
  · intro w hw
    exact ⟨hw.2, by rw [← hcoe]; exact PH.right_inv hw.1⟩
  · intro w hw
    have h := PH.hasDerivAt_symm hw.1 hw.2.2.2 (by rw [hcoe]; exact (hf _).hasDerivAt)
    exact h.differentiableAt.differentiableWithinAt

/-- A one-variable holomorphic parametrisation with an ambient differentiable left inverse gives a
`SmoothProj` chart (dimension one) at every point of its image. -/
lemma cm_chart_of {n : ℕ} {X : Set (HSpace n)} {x : HSpace n} {U : Set ℂ} {V W : Set (HSpace n)}
    {g : ℂ → Fin (n + 1) → ℂ} {h : HSpace n → ℂ}
    (hU : IsOpen U) (hg : DifferentiableOn ℂ g U) (hgX : ∀ u ∈ U, g u ≠ 0 ∧ projPt (g u) ∈ X)
    (hV : IsOpen V) (hx : x ∈ V) (himg : (fun u => projPt (g u)) '' U = X ∩ V)
    (hVW : V ⊆ W) (hh : ∀ P ∈ W, DifferentiableAt ℝ h P)
    (hleft : ∀ u ∈ U, h (projPt (g u)) = u) :
    ∃ (U' : Set (HChartSpace 1)) (V' : Set (HSpace n)) (g' : HChartSpace 1 → (Fin (n + 1) → ℂ))
      (h' : HSpace n → HChartSpace 1),
      HolLiftInto X U' g' ∧ IsOpen V' ∧ x ∈ V' ∧
      (fun u => projPt (g' u)) '' U' = X ∩ V' ∧
      ContinuousOn h' (X ∩ V') ∧ (∀ u ∈ U', h' (projPt (g' u)) = u) ∧
      ∀ u ∈ U', Function.Injective (fderiv ℝ (fun t => projPt (g' t)) u) := by
  let e : HChartSpace 1 →L[ℂ] ℂ := ContinuousLinearMap.proj 0
  have he : ∀ v : HChartSpace 1, e v = v 0 := fun _ => rfl
  have hconst : ∀ v : HChartSpace 1, (fun _ : Fin 1 => v 0) = v := fun v => by
    funext i; fin_cases i; rfl
  have hU' : IsOpen ((fun v : HChartSpace 1 => v 0) ⁻¹' U) := hU.preimage e.continuous
  refine ⟨(fun v : HChartSpace 1 => v 0) ⁻¹' U, V, fun v => g (v 0), fun P _ => h P,
    ⟨hU', ?_, fun v hv => hgX _ hv⟩, hV, hx, ?_, ?_, ?_, ?_⟩
  · intro v hv
    exact ((hg _ hv).differentiableAt (hU.mem_nhds hv)).comp v e.differentiableAt
      |>.differentiableWithinAt
  · rw [← himg]
    ext P
    constructor
    · rintro ⟨v, hv, rfl⟩; exact ⟨v 0, hv, rfl⟩
    · rintro ⟨c, hc, rfl⟩; exact ⟨fun _ => c, hc, rfl⟩
  · refine continuousOn_pi.2 fun _ => fun P hP => ?_
    exact (hh P (hVW hP.2)).continuousAt.continuousWithinAt
  · intro v hv
    simp only [hleft _ hv]
    exact hconst v
  · intro v hv
    have hgv := hgX _ hv
    have hF : DifferentiableAt ℝ (fun t : HChartSpace 1 => projPt (g (t 0))) v :=
      DifferentiableAt.comp (g := projPt (n := n)) v (projPt_differentiableAt_gen hgv.1)
        ((((hg _ hv).differentiableAt (hU.mem_nhds hv)).comp v e.differentiableAt).restrictScalars ℝ)
    have hPV : projPt (g (v 0)) ∈ V := by
      have : projPt (g (v 0)) ∈ X ∩ V := himg ▸ ⟨v 0, hv, rfl⟩
      exact this.2
    have hH : DifferentiableAt ℝ (fun P : HSpace n => fun _ : Fin 1 => h P) (projPt (g (v 0))) :=
      differentiableAt_pi.2 fun _ => hh _ (hVW hPV)
    have hcomp := hH.hasFDerivAt.comp v hF.hasFDerivAt
    have hid : HasFDerivAt (fun t : HChartSpace 1 => (fun _ : Fin 1 => h (projPt (g (t 0)))))
        (ContinuousLinearMap.id ℝ (HChartSpace 1)) v := by
      refine (hasFDerivAt_id v).congr_of_eventuallyEq ?_
      filter_upwards [hU'.mem_nhds hv] with t ht
      simp only [hleft _ ht]
      exact hconst t
    have huniq := hcomp.unique hid
    intro a b hab
    have := congrArg (fun L : HChartSpace 1 →L[ℝ] HChartSpace 1 => L a) huniq
    have h2 := congrArg (fun L : HChartSpace 1 →L[ℝ] HChartSpace 1 => L b) huniq
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at this h2
    rw [← this, ← h2, hab]

lemma cm_projPt_kk {n : ℕ} (z : Fin (n + 1) → ℂ) (k : Fin (n + 1)) (hz : z ≠ 0) :
    projPt z (k, k) ≠ 0 ↔ z k ≠ 0 := by
  have hN := normSum_ne_zero hz
  simp only [projPt, ne_eq, div_eq_zero_iff, hN, or_false, mul_eq_zero, star_eq_zero, or_self]

lemma cm_projPt_ratio {n : ℕ} (z : Fin (n + 1) → ℂ) {k : Fin (n + 1)} (hk : z k ≠ 0)
    (i : Fin (n + 1)) : projPt z (i, k) / projPt z (k, k) = z i / z k := by
  have hz : z ≠ 0 := fun h => hk (by rw [h]; rfl)
  have hN := normSum_ne_zero hz
  have hs : star (z k) ≠ 0 := star_ne_zero.2 hk
  simp only [projPt]
  field_simp

lemma cm_projPt_normalize {n : ℕ} (z : Fin (n + 1) → ℂ) {k : Fin (n + 1)} (hk : z k ≠ 0) :
    projPt z = projPt (fun i => z i / z k) := by
  rw [show (fun i => z i / z k) = (z k)⁻¹ • z from by
    funext i; simp [div_eq_inv_mul], ret_projPt_smul (inv_ne_zero hk)]

lemma cm_ratio_differentiableAt {n : ℕ} (i k : Fin (n + 1)) {P : HSpace n} (hP : P (k, k) ≠ 0) :
    DifferentiableAt ℝ (fun Q : HSpace n => Q (i, k) / Q (k, k)) P := by
  have h1 : DifferentiableAt ℝ (fun Q : HSpace n => Q (i, k)) P := differentiableAt_apply _ _
  have h2 : DifferentiableAt ℝ (fun Q : HSpace n => Q (k, k)) P := differentiableAt_apply _ _
  simp only [div_eq_mul_inv]
  exact h1.mul (h2.inv hP)

lemma cm_isOpen_kk {n : ℕ} (k : Fin (n + 1)) : IsOpen {P : HSpace n | P (k, k) ≠ 0} :=
  isOpen_ne_fun (continuous_apply _) continuous_const

lemma cm_ratio_continuousOn {n : ℕ} (i k : Fin (n + 1)) :
    ContinuousOn (fun Q : HSpace n => Q (i, k) / Q (k, k)) {P : HSpace n | P (k, k) ≠ 0} :=
  fun _ hP => (cm_ratio_differentiableAt i k hP).continuousAt.continuousWithinAt

/-- The chart clause of `SmoothProj` (dimension one) at a point. -/
def HasChart1 {n : ℕ} (X : Set (HSpace n)) (x : HSpace n) : Prop :=
  ∃ (U : Set (HChartSpace 1)) (V : Set (HSpace n)) (g : HChartSpace 1 → (Fin (n + 1) → ℂ))
    (h : HSpace n → HChartSpace 1),
    HolLiftInto X U g ∧ IsOpen V ∧ x ∈ V ∧ (fun u => projPt (g u)) '' U = X ∩ V ∧
    ContinuousOn h (X ∩ V) ∧ (∀ u ∈ U, h (projPt (g u)) = u) ∧
    ∀ u ∈ U, Function.Injective (fderiv ℝ (fun t => projPt (g t)) u)

lemma cm_vec_ne_zero_2 (a b : ℂ) : (![a, b, 1] : Fin 3 → ℂ) ≠ 0 := fun h => by
  have := congrFun h 2; simp at this

lemma cm_vec_ne_zero_1 (a c : ℂ) : (![a, 1, c] : Fin 3 → ℂ) ≠ 0 := fun h => by
  have := congrFun h 1; simp at this

lemma cm_ratio_affine (a b : ℂ) :
    projPt (![a, b, 1] : Fin 3 → ℂ) (0, 2) / projPt (![a, b, 1] : Fin 3 → ℂ) (2, 2) = a ∧
    projPt (![a, b, 1] : Fin 3 → ℂ) (1, 2) / projPt (![a, b, 1] : Fin 3 → ℂ) (2, 2) = b ∧
    projPt (![a, b, 1] : Fin 3 → ℂ) (2, 2) ≠ 0 := by
  have hk : (![a, b, 1] : Fin 3 → ℂ) 2 ≠ 0 := by simp
  refine ⟨?_, ?_, (cm_projPt_kk _ 2 (cm_vec_ne_zero_2 a b)).2 hk⟩
  · rw [cm_projPt_ratio _ hk]; simp
  · rw [cm_projPt_ratio _ hk]; simp

lemma cm_ratio_inf (a c : ℂ) :
    projPt (![a, 1, c] : Fin 3 → ℂ) (0, 1) / projPt (![a, 1, c] : Fin 3 → ℂ) (1, 1) = a ∧
    projPt (![a, 1, c] : Fin 3 → ℂ) (2, 1) / projPt (![a, 1, c] : Fin 3 → ℂ) (1, 1) = c ∧
    projPt (![a, 1, c] : Fin 3 → ℂ) (1, 1) ≠ 0 := by
  have hk : (![a, 1, c] : Fin 3 → ℂ) 1 ≠ 0 := by simp
  refine ⟨?_, ?_, (cm_projPt_kk _ 1 (cm_vec_ne_zero_1 a c)).2 hk⟩
  · rw [cm_projPt_ratio _ hk]; simp
  · rw [cm_projPt_ratio _ hk]; simp

lemma cm_mem_affine {a b : ℂ} (h : b ^ 2 = a ^ 3 - a) : projPt (![a, b, 1] : Fin 3 → ℂ) ∈ cmE :=
  ⟨_, cm_vec_ne_zero_2 a b, rfl, by simp [h]⟩

lemma cm_mem_inf {a c : ℂ} (h : c = a ^ 3 - a * c ^ 2) : projPt (![a, 1, c] : Fin 3 → ℂ) ∈ cmE :=
  ⟨_, cm_vec_ne_zero_1 a c, rfl, by
    simp only [Matrix.cons_val, one_pow, one_mul]
    linear_combination h⟩

lemma cm_affine_of_mem {P : HSpace 2} (hP : P ∈ cmE) (h2 : P (2, 2) ≠ 0) :
    ∃ a b : ℂ, b ^ 2 = a ^ 3 - a ∧ P = projPt (![a, b, 1] : Fin 3 → ℂ) := by
  obtain ⟨z, hz, rfl, he⟩ := hP
  have hk : z 2 ≠ 0 := (cm_projPt_kk z 2 hz).1 h2
  refine ⟨z 0 / z 2, z 1 / z 2, ?_, ?_⟩
  · have h0 : z 0 = z 0 / z 2 * z 2 := by field_simp
    have h1 : z 1 = z 1 / z 2 * z 2 := by field_simp
    rw [h0, h1] at he
    have h3 : (z 2) ^ 3 * ((z 1 / z 2) ^ 2 - ((z 0 / z 2) ^ 3 - z 0 / z 2)) = 0 := by
      linear_combination he
    exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left (pow_ne_zero 3 hk))
  · rw [cm_projPt_normalize z hk]
    congr 1
    funext i
    fin_cases i <;> simp [hk]

lemma cm_inf_of_mem {P : HSpace 2} (hP : P ∈ cmE) (h1 : P (1, 1) ≠ 0) :
    ∃ a c : ℂ, c = a ^ 3 - a * c ^ 2 ∧ P = projPt (![a, 1, c] : Fin 3 → ℂ) := by
  obtain ⟨z, hz, rfl, he⟩ := hP
  have hk : z 1 ≠ 0 := (cm_projPt_kk z 1 hz).1 h1
  refine ⟨z 0 / z 1, z 2 / z 1, ?_, ?_⟩
  · have h0 : z 0 = z 0 / z 1 * z 1 := by field_simp
    have h2 : z 2 = z 2 / z 1 * z 1 := by field_simp
    rw [h0, h2] at he
    have h3 : (z 1) ^ 3 * (z 2 / z 1 - ((z 0 / z 1) ^ 3 - z 0 / z 1 * (z 2 / z 1) ^ 2)) = 0 := by
      linear_combination he
    exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left (pow_ne_zero 3 hk))
  · rw [cm_projPt_normalize z hk]
    congr 1
    funext i
    fin_cases i <;> simp [hk]

lemma cm_sq_strict (s : ℂ) : HasStrictDerivAt (fun t : ℂ => t ^ 2) (2 * s) s := by
  simpa using hasStrictDerivAt_pow 2 s

lemma cm_cubic_strict (s : ℂ) : HasStrictDerivAt (fun t : ℂ => t ^ 3 - t) (3 * s ^ 2 - 1) s := by
  have h := (hasStrictDerivAt_pow 3 s).sub (hasStrictDerivAt_id s)
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one] at h
  exact h

lemma cm_vec_diffOn {U : Set ℂ} {f₀ f₁ f₂ : ℂ → ℂ} (h₀ : DifferentiableOn ℂ f₀ U)
    (h₁ : DifferentiableOn ℂ f₁ U) (h₂ : DifferentiableOn ℂ f₂ U) :
    DifferentiableOn ℂ (fun u => (![f₀ u, f₁ u, f₂ u] : Fin 3 → ℂ)) U := by
  refine differentiableOn_pi.2 fun i => ?_
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂

/-- Chart at an affine point with `y ≠ 0`: parameter `x`, `y` a local square-root branch. -/
lemma cmE_chart_A {x₀ y₀ : ℂ} (he : y₀ ^ 2 = x₀ ^ 3 - x₀) (hy : y₀ ≠ 0) :
    HasChart1 cmE (projPt (![x₀, y₀, 1] : Fin 3 → ℂ)) := by
  obtain ⟨S, T, σ, hS, hT, hyS, -, hfS, hσT, hσd⟩ := cm_localInv cm_sq_strict
    (by fun_prop) (a := y₀) (mul_ne_zero two_ne_zero hy) isOpen_univ (Set.mem_univ _)
  let p : ℂ → ℂ := fun t => t ^ 3 - t
  have hpc : Continuous p := by fun_prop
  have hpd : Differentiable ℂ p := fun t => (cm_cubic_strict t).hasDerivAt.differentiableAt
  let U := p ⁻¹' T
  have hU : IsOpen U := hT.preimage hpc
  let W : Set (HSpace 2) := {P | P (2, 2) ≠ 0}
  let r₀ : HSpace 2 → ℂ := fun Q => Q (0, 2) / Q (2, 2)
  let r₁ : HSpace 2 → ℂ := fun Q => Q (1, 2) / Q (2, 2)
  let V : Set (HSpace 2) := (W ∩ r₁ ⁻¹' S) ∩ r₀ ⁻¹' U
  have hWS : IsOpen (W ∩ r₁ ⁻¹' S) := (cm_ratio_continuousOn 1 2).isOpen_inter_preimage (cm_isOpen_kk 2) hS
  have hV : IsOpen V := ((cm_ratio_continuousOn 0 2).mono Set.inter_subset_left).isOpen_inter_preimage hWS hU
  have hσp : ∀ u ∈ U, σ (p u) ^ 2 = u ^ 3 - u := fun u hu => (hσT _ hu).2
  refine cm_chart_of (U := U) (V := V) (W := W) (g := fun u => ![u, σ (p u), 1]) (h := r₀)
    hU (cm_vec_diffOn differentiableOn_id (hσd.comp hpd.differentiableOn fun _ h => h)
      (differentiableOn_const _))
    (fun u hu => ⟨cm_vec_ne_zero_2 _ _, cm_mem_affine (hσp u hu)⟩) hV ?_ ?_
    (fun P hP => hP.1.1) (fun P hP => cm_ratio_differentiableAt 0 2 hP) ?_
  · obtain ⟨h0, h1, h2⟩ := cm_ratio_affine x₀ y₀
    refine ⟨⟨h2, ?_⟩, ?_⟩
    · show r₁ _ ∈ S; simp only [r₁]; rw [h1]; exact hyS
    · show r₀ _ ∈ U; simp only [r₀]; rw [h0]
      show p x₀ ∈ T
      have : p x₀ = y₀ ^ 2 := he.symm
      rw [this]; exact (hfS y₀ hyS).1
  · ext P
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨h0, h1, h2⟩ := cm_ratio_affine u (σ (p u))
      refine ⟨cm_mem_affine (hσp u hu), ⟨h2, ?_⟩, ?_⟩
      · show r₁ _ ∈ S; simp only [r₁]; rw [h1]; exact (hσT _ hu).1
      · show r₀ _ ∈ U; simp only [r₀]; rw [h0]; exact hu
    · rintro ⟨hP, ⟨hW, h1⟩, h0⟩
      obtain ⟨a, b, hab, rfl⟩ := cm_affine_of_mem hP hW
      obtain ⟨e0, e1, -⟩ := cm_ratio_affine a b
      have hb : b ∈ S := by have := h1; simp only [Set.mem_preimage, r₁] at this; rwa [e1] at this
      have ha : a ∈ U := by have := h0; simp only [Set.mem_preimage, r₀] at this; rwa [e0] at this
      have hσ : σ (p a) = b := by
        have : p a = b ^ 2 := hab.symm
        rw [this]; exact (hfS b hb).2
      exact ⟨a, ha, by simp only [hσ]⟩
  · intro u _
    exact (cm_ratio_affine u (σ (p u))).1

/-- Chart at an affine point with `3x² - 1 ≠ 0` (in particular the three points with `y = 0`):
parameter `y`, `x` a local inverse of `x³ - x` evaluated at `y²`. -/
lemma cmE_chart_B {x₀ y₀ : ℂ} (he : y₀ ^ 2 = x₀ ^ 3 - x₀) (hx : 3 * x₀ ^ 2 - 1 ≠ 0) :
    HasChart1 cmE (projPt (![x₀, y₀, 1] : Fin 3 → ℂ)) := by
  obtain ⟨S, T, τ, hS, hT, hxS, -, hfS, hτT, hτd⟩ := cm_localInv cm_cubic_strict
    (by fun_prop) (a := x₀) hx isOpen_univ (Set.mem_univ _)
  let q : ℂ → ℂ := fun t => t ^ 2
  have hqc : Continuous q := by fun_prop
  have hqd : Differentiable ℂ q := fun t => (cm_sq_strict t).hasDerivAt.differentiableAt
  let U := q ⁻¹' T
  have hU : IsOpen U := hT.preimage hqc
  let W : Set (HSpace 2) := {P | P (2, 2) ≠ 0}
  let r₀ : HSpace 2 → ℂ := fun Q => Q (0, 2) / Q (2, 2)
  let r₁ : HSpace 2 → ℂ := fun Q => Q (1, 2) / Q (2, 2)
  let V : Set (HSpace 2) := (W ∩ r₀ ⁻¹' S) ∩ r₁ ⁻¹' U
  have hWS : IsOpen (W ∩ r₀ ⁻¹' S) := (cm_ratio_continuousOn 0 2).isOpen_inter_preimage (cm_isOpen_kk 2) hS
  have hV : IsOpen V := ((cm_ratio_continuousOn 1 2).mono Set.inter_subset_left).isOpen_inter_preimage hWS hU
  have hτq : ∀ u ∈ U, u ^ 2 = τ (q u) ^ 3 - τ (q u) := fun u hu => (hτT _ hu).2.symm
  refine cm_chart_of (U := U) (V := V) (W := W) (g := fun u => ![τ (q u), u, 1]) (h := r₁)
    hU (cm_vec_diffOn (hτd.comp hqd.differentiableOn fun _ h => h) differentiableOn_id
      (differentiableOn_const _))
    (fun u hu => ⟨cm_vec_ne_zero_2 _ _, cm_mem_affine (hτq u hu)⟩) hV ?_ ?_
    (fun P hP => hP.1.1) (fun P hP => cm_ratio_differentiableAt 1 2 hP) ?_
  · obtain ⟨h0, h1, h2⟩ := cm_ratio_affine x₀ y₀
    refine ⟨⟨h2, ?_⟩, ?_⟩
    · show r₀ _ ∈ S; simp only [r₀]; rw [h0]; exact hxS
    · show r₁ _ ∈ U; simp only [r₁]; rw [h1]
      show q y₀ ∈ T
      have : q y₀ = x₀ ^ 3 - x₀ := he
      rw [this]; exact (hfS x₀ hxS).1
  · ext P
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨h0, h1, h2⟩ := cm_ratio_affine (τ (q u)) u
      refine ⟨cm_mem_affine (hτq u hu), ⟨h2, ?_⟩, ?_⟩
      · show r₀ _ ∈ S; simp only [r₀]; rw [h0]; exact (hτT _ hu).1
      · show r₁ _ ∈ U; simp only [r₁]; rw [h1]; exact hu
    · rintro ⟨hP, ⟨hW, h0⟩, h1⟩
      obtain ⟨a, b, hab, rfl⟩ := cm_affine_of_mem hP hW
      obtain ⟨e0, e1, -⟩ := cm_ratio_affine a b
      have ha : a ∈ S := by have := h0; simp only [Set.mem_preimage, r₀] at this; rwa [e0] at this
      have hb : b ∈ U := by have := h1; simp only [Set.mem_preimage, r₁] at this; rwa [e1] at this
      have hτ : τ (q b) = a := by
        have : q b = a ^ 3 - a := hab
        rw [this]; exact (hfS a ha).2
      exact ⟨b, hb, by simp only [hτ]⟩
  · intro u _
    exact (cm_ratio_affine (τ (q u)) u).2.1

/-- Chart at the point at infinity `[0 : 1 : 0]`: in the chart `y = 1`, parameter `x`,
`z = 2x³ / (1 + s)` with `s` the square-root branch of `1 + 4x⁴` near `1` (so `s = 2xz + 1`). -/
lemma cmE_chart_C : HasChart1 cmE (projPt (![0, 1, 0] : Fin 3 → ℂ)) := by
  obtain ⟨S, T, σ, hS, hT, h1S, hSO, hfS, hσT, hσd⟩ := cm_localInv cm_sq_strict
    (by fun_prop) (a := 1) (by norm_num) (isOpen_lt continuous_const Complex.continuous_re)
    (show (0 : ℝ) < (1 : ℂ).re by simp)
  have hσne : ∀ w ∈ T, 1 + σ w ≠ 0 := fun w hw h => by
    have hre : 0 < (σ w).re := hSO (hσT w hw).1
    have : (1 + σ w).re = 0 := by rw [h]; simp
    rw [Complex.add_re, Complex.one_re] at this
    linarith
  let m : ℂ → ℂ := fun t => 1 + 4 * t ^ 4
  have hmc : Continuous m := by fun_prop
  have hmd : Differentiable ℂ m := by fun_prop
  let U := m ⁻¹' T
  have hU : IsOpen U := hT.preimage hmc
  let c : ℂ → ℂ := fun t => 2 * t ^ 3 / (1 + σ (m t))
  have hc : ∀ u ∈ U, c u = u ^ 3 - u * c u ^ 2 := by
    intro u hu
    have hs : σ (m u) ^ 2 = 1 + 4 * u ^ 4 := (hσT _ hu).2
    have hn := hσne _ hu
    simp only [c]
    field_simp
    linear_combination (-(u ^ 3)) * hs
  have hcd : DifferentiableOn ℂ c U := by
    refine DifferentiableOn.div (by fun_prop) ((differentiableOn_const _).add
      (hσd.comp hmd.differentiableOn fun _ h => h)) fun u hu => hσne _ hu
  let W : Set (HSpace 2) := {P | P (1, 1) ≠ 0}
  let r₀ : HSpace 2 → ℂ := fun Q => Q (0, 1) / Q (1, 1)
  let r₂ : HSpace 2 → ℂ := fun Q => Q (2, 1) / Q (1, 1)
  let k : HSpace 2 → ℂ := fun Q => 2 * r₀ Q * r₂ Q + 1
  have hkc : ContinuousOn k W := by
    have h0 := cm_ratio_continuousOn (n := 2) 0 1
    have h2 := cm_ratio_continuousOn (n := 2) 2 1
    exact ((continuousOn_const.mul h0).mul h2).add continuousOn_const
  let V : Set (HSpace 2) := (W ∩ r₀ ⁻¹' U) ∩ k ⁻¹' S
  have hWU : IsOpen (W ∩ r₀ ⁻¹' U) :=
    (cm_ratio_continuousOn 0 1).isOpen_inter_preimage (cm_isOpen_kk 1) hU
  have hV : IsOpen V := (hkc.mono Set.inter_subset_left).isOpen_inter_preimage hWU hS
  have hkS : ∀ u ∈ U, 2 * u * c u + 1 = σ (m u) := by
    intro u hu
    have hs : σ (m u) ^ 2 = 1 + 4 * u ^ 4 := (hσT _ hu).2
    have hn := hσne _ hu
    simp only [c]
    field_simp
    linear_combination (-1) * hs
  refine cm_chart_of (U := U) (V := V) (W := W) (g := fun u => ![u, 1, c u]) (h := r₀)
    hU (cm_vec_diffOn differentiableOn_id (differentiableOn_const _) hcd)
    (fun u hu => ⟨cm_vec_ne_zero_1 _ _, cm_mem_inf (hc u hu)⟩) hV ?_ ?_
    (fun P hP => hP.1.1) (fun P hP => cm_ratio_differentiableAt 0 1 hP) ?_
  · obtain ⟨h0, h2, h1⟩ := cm_ratio_inf 0 0
    refine ⟨⟨h1, ?_⟩, ?_⟩
    · show r₀ _ ∈ U; simp only [r₀]; rw [h0]
      show m 0 ∈ T
      have : m 0 = 1 ^ 2 := by simp [m]
      rw [this]; exact (hfS 1 h1S).1
    · show k _ ∈ S; simp only [k, r₀, r₂]; rw [h0, h2]; simpa using h1S
  · ext P
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨h0, h2, h1⟩ := cm_ratio_inf u (c u)
      refine ⟨cm_mem_inf (hc u hu), ⟨h1, ?_⟩, ?_⟩
      · show r₀ _ ∈ U; simp only [r₀]; rw [h0]; exact hu
      · show k _ ∈ S; simp only [k, r₀, r₂]; rw [h0, h2, hkS u hu]; exact (hσT _ hu).1
    · rintro ⟨hP, ⟨hW, h0⟩, hk⟩
      obtain ⟨a, z, haz, rfl⟩ := cm_inf_of_mem hP hW
      obtain ⟨e0, e2, -⟩ := cm_ratio_inf a z
      have ha : a ∈ U := by have := h0; simp only [Set.mem_preimage, r₀] at this; rwa [e0] at this
      have hs : 2 * a * z + 1 ∈ S := by
        have := hk; simp only [Set.mem_preimage, k, r₀, r₂] at this; rwa [e0, e2] at this
      have hsq : (2 * a * z + 1) ^ 2 = m a := by simp only [m]; linear_combination 4 * a * haz
      have hσ : σ (m a) = 2 * a * z + 1 := by rw [← hsq]; exact (hfS _ hs).2
      have hcz : c a = z := by
        have hn : 1 + σ (m a) ≠ 0 := hσne _ ha
        simp only [c]
        rw [div_eq_iff hn, hσ]
        linear_combination (-2) * haz
      exact ⟨a, ha, by simp only [hcz]⟩
  · intro u _
    exact (cm_ratio_inf u (c u)).1

/-- Every point of `cmE` has a chart. -/
theorem cmE_hasChart {P : HSpace 2} (hP : P ∈ cmE) : HasChart1 cmE P := by
  by_cases h2 : P (2, 2) = 0
  · obtain ⟨z, hz, rfl, he⟩ := hP
    have hz2 : z 2 = 0 := by
      by_contra h; exact ((cm_projPt_kk z 2 hz).2 h) h2
    have hz0 : z 0 = 0 := by
      rw [hz2] at he
      have : z 0 ^ 3 = 0 := by linear_combination -he
      exact pow_eq_zero_iff (by norm_num) |>.1 this
    have hz1 : z 1 ≠ 0 := by
      intro h1; apply hz; funext i; fin_cases i
      · exact hz0
      · exact h1
      · exact hz2
    have : projPt z = projPt (![0, 1, 0] : Fin 3 → ℂ) := by
      rw [cm_projPt_normalize z hz1]
      congr 1
      funext i
      fin_cases i <;> simp [hz0, hz2, hz1]
    rw [this]
    exact cmE_chart_C
  · obtain ⟨a, b, hab, rfl⟩ := cm_affine_of_mem hP h2
    by_cases hb : b = 0
    · refine cmE_chart_B hab fun h => ?_
      have hm : a * (a ^ 2 - 1) = 0 := by rw [hb] at hab; linear_combination -hab
      rcases mul_eq_zero.1 hm with h0 | h1
      · rw [h0] at h; norm_num at h
      · have : (2 : ℂ) = 0 := by linear_combination h - 3 * h1
        norm_num at this
    · exact cmE_chart_A hab hb

/-- `cmE` is smooth projective of dimension one, given that it is connected. -/
theorem cmE_smoothProj_of_isConnected (h : IsConnected cmE) : SmoothProj 2 1 cmE :=
  ⟨cmE_projAlg, h, fun _ hx => cmE_hasChart hx⟩

/-- The 2-torus `segreT2` is connected. -/
lemma segreT2_isConnected : IsConnected segreT2 := by
  let E : (Fin 2 → ℝ) → (Fin 2 → ℂ) := fun x i => Complex.exp ((x i : ℂ) * Complex.I)
  have hE : Continuous E := by fun_prop
  have himg : E '' Set.univ = segreT2 := by
    ext v
    constructor
    · rintro ⟨x, -, rfl⟩ i
      exact Complex.norm_exp_ofReal_mul_I _
    · intro hv
      refine ⟨fun i => Complex.arg (v i), Set.mem_univ _, ?_⟩
      funext i
      have h := Complex.norm_mul_exp_arg_mul_I (v i)
      rw [hv i, Complex.ofReal_one, one_mul] at h
      exact h
  rw [← himg]
  exact isConnected_univ.image E hE.continuousOn

/-- Connectedness of `cmE` from any continuous map from the 2-torus onto it. -/
lemma cmE_isConnected_of_surj {φ : (Fin 2 → ℂ) → HSpace 2} (hφ : ContinuousOn φ segreT2)
    (hmaps : Set.MapsTo φ segreT2 cmE) (hsurj : ∀ P ∈ cmE, ∃ v ∈ segreT2, φ v = P) :
    IsConnected cmE := by
  have : φ '' segreT2 = cmE := by
    ext P
    constructor
    · rintro ⟨v, hv, rfl⟩; exact hmaps hv
    · intro hP; obtain ⟨v, hv, rfl⟩ := hsurj P hP; exact ⟨v, hv, rfl⟩
  rw [← this]
  exact segreT2_isConnected.image φ hφ

/-- `cmE` is smooth projective, given a torus parametrisation with a left inverse (Agy's A2a). -/
theorem cmE_smoothProj_of_param {φ : (Fin 2 → ℂ) → HSpace 2} {ψ : HSpace 2 → (Fin 2 → ℂ)}
    (hφ : ContinuousOn φ segreT2) (hmaps : Set.MapsTo φ segreT2 cmE)
    (hψ : Set.MapsTo ψ cmE segreT2) (hφψ : ∀ P ∈ cmE, φ (ψ P) = P) : SmoothProj 2 1 cmE :=
  cmE_smoothProj_of_isConnected
    (cmE_isConnected_of_surj hφ hmaps fun P hP => ⟨ψ P, hψ hP, hφψ P hP⟩)

/-- Hence `E × E` (Segre product in `CP⁸`) is smooth projective of dimension two. -/
theorem cmEE_smoothProj_of_param {φ : (Fin 2 → ℂ) → HSpace 2} {ψ : HSpace 2 → (Fin 2 → ℂ)}
    (hφ : ContinuousOn φ segreT2) (hmaps : Set.MapsTo φ segreT2 cmE)
    (hψ : Set.MapsTo ψ cmE segreT2) (hφψ : ∀ P ∈ cmE, φ (ψ P) = P) :
    SmoothProj 8 2 (segreProd cmE cmE) :=
  segreProd_smoothProj (cmE_smoothProj_of_param hφ hmaps hψ hφψ)
    (cmE_smoothProj_of_param hφ hmaps hψ hφψ)

end CMCurve


/-! ## Segre Product `E_Gauss × E_Gauss ⊆ HSpace 8` Homology & Period Transfer

Combines `T4HomeoTransfer` (`t4_homeo_transfer_section.lean`), `SegreProd`
(`claude_segre_product_section.lean`), and `GaussianEHomeo` (`gaussian_e_homeo_section.lean`)
to prove that on `gaussEE = segreProd gaussE gaussE ⊆ HSpace 8` (smooth projective by
`gaussEE_smoothProj`, via `cmEE_smoothProj_of_param`), there exist six smooth 2-cycles `C a b`
in `gaussEE` (continuously homologous to the six pushed torus cycles) such that every smooth 2-cycle on `gaussEE` is smoothly homologous in `gaussEE` to
a rational combination of `C a b`, and has the corresponding `OffDiagonalTest` period identity. -/

section GaussianEETransfer

lemma gaussE_hTr {P : HSpace 2} (hP : P ∈ gaussE) : hTr P = 1 := by
  obtain ⟨z, hz, rfl, _⟩ := hP
  exact hTr_projPt hz

/-- The Segre product of two copies of the Gaussian elliptic curve `y^2 z = x^3 - x z^2`. -/
def gaussEE : Set (HSpace 8) :=
  segreProd gaussE gaussE

/-- Explicit algebraic torus parametrisation `t4_T4 → gaussEE`. -/
noncomputable def gaussEE_phi : (Fin 4 → ℂ) → HSpace 8 :=
  segreProdPhi gaussE_phi gaussE_phi

/-- Explicit inverse `gaussEE → t4_T4`. -/
noncomputable def gaussEE_psi : HSpace 8 → (Fin 4 → ℂ) :=
  segreProdPsi gaussE_psi gaussE_psi

theorem gaussEE_phi_continuousOn : ContinuousOn gaussEE_phi t4_T4 :=
  segreProdPhi_continuousOn gaussE_phi_continuousOn gaussE_phi_continuousOn

theorem gaussEE_psi_continuousOn : ContinuousOn gaussEE_psi gaussEE :=
  segreProdPsi_continuousOn (fun _ hP => gaussE_hTr hP) (fun _ hQ => gaussE_hTr hQ)
    gaussE_psi_continuousOn gaussE_psi_continuousOn

lemma gaussE_eq_cmE : gaussE = cmE := rfl

/-- `E × E` for the Gaussian curve is smooth projective (no hypothesis). -/
theorem gaussEE_smoothProj : SmoothProj 8 2 gaussEE := by
  unfold gaussEE
  rw [gaussE_eq_cmE]
  exact cmEE_smoothProj_of_param gaussE_phi_continuousOn gaussE_phi_mapsTo gaussE_psi_mapsTo
    fun _ hP => gaussE_phi_psi hP

theorem gaussEE_maps :
    Set.MapsTo gaussEE_phi t4_T4 gaussEE ∧
      (∀ M ∈ gaussEE, gaussEE_psi M ∈ t4_T4) ∧
      ∀ M ∈ gaussEE, gaussEE_phi (gaussEE_psi M) = M :=
  segreProd_maps gaussE_phi_mapsTo gaussE_phi_mapsTo gaussE_psi_mapsTo gaussE_psi_mapsTo
    (fun _ hP => gaussE_phi_psi hP) (fun _ hQ => gaussE_phi_psi hQ)
    (fun _ hP => gaussE_hTr hP) (fun _ hQ => gaussE_hTr hQ)

theorem gaussEE_psi_phi {u : Fin 4 → ℂ} (hu : u ∈ t4_T4) :
    gaussEE_psi (gaussEE_phi u) = u := by
  have hP : gaussE_phi (t4L u) ∈ gaussE := gaussE_phi_mapsTo (t4L_mem hu)
  have hQ : gaussE_phi (t4R u) ∈ gaussE := gaussE_phi_mapsTo (t4R_mem hu)
  simp only [gaussEE_psi, gaussEE_phi, segreProdPsi, segreProdPhi,
    segrePr1_segre, segrePr2_segre, gaussE_hTr hP, gaussE_hTr hQ, one_smul,
    gaussE_psi_phi (t4L_mem hu), gaussE_psi_phi (t4R_mem hu)]
  funext i
  fin_cases i <;> rfl

/-- Arbitrary smooth 2-cycles on `gaussEE` are smoothly homologous in `gaussEE` to rational
combinations of six fixed smooth 2-cycles (each continuously homologous to a torus image). -/
theorem gaussEE_deg2_homologous :
    ∃ C : Fin 4 → Fin 4 → Chain 2 (HSpace 8),
      (∀ a b, ChainIn gaussEE (C a b) ∧ IsSmoothChain (C a b) ∧ boundary 1 (C a b) = 0 ∧
        ∃ H : Chain 3 (HSpace 8), ChainIn gaussEE H ∧
          boundary 2 H = pushChainOn t4_T4 gaussEE_phi gaussEE_phi_continuousOn
            (t4_torusCycle a b) - C a b) ∧
      ∀ {c : Chain 2 (HSpace 8)}, ChainIn gaussEE c → IsSmoothChain c → boundary 1 c = 0 →
        ∃ (q : Fin 4 → Fin 4 → ℚ) (B : Chain 3 (HSpace 8)),
          ChainIn gaussEE B ∧ IsSmoothChain B ∧ boundary 2 B = c - torusGenComb C q :=
  torus_deg2_homologous_of_homeo gaussEE_smoothProj gaussEE_phi_continuousOn gaussEE_maps.1
    gaussEE_psi_continuousOn gaussEE_maps.2.1 gaussEE_maps.2.2

/-- Arbitrary smooth 2-cycles on `gaussEE` satisfy the `OffDiagonalTest` period span identity
against the six smooth 2-cycle generators, with rational coefficients independent of `ω`. -/
theorem gaussEE_offDiagonal_period_eq :
    ∃ C : Fin 4 → Fin 4 → Chain (2 * 1) (HSpace 8),
      (∀ a b, ChainIn gaussEE (C a b) ∧ IsSmoothChain (C a b) ∧ boundary 1 (C a b) = 0 ∧
        ∃ H : Chain 3 (HSpace 8), ChainIn gaussEE H ∧
          boundary 2 H = pushChainOn t4_T4 gaussEE_phi gaussEE_phi_continuousOn
            (t4_torusCycle a b) - C a b) ∧
      ∀ {c : Chain (2 * 1) (HSpace 8)}, ChainIn gaussEE c → IsSmoothChain c →
        boundary 1 c = 0 →
        ∃ q : Fin 4 → Fin 4 → ℚ, ∀ ω : AmbientForm (HSpace 8) (2 * 1),
          OffDiagonalTest gaussEE 2 1 ω →
          period ω c = ∑ a : Fin 4, ∑ b : Fin 4,
            if a < b then (q a b : ℂ) * period ω (C a b) else 0 :=
  torus_offDiagonal_period_eq_of_homeo gaussEE_smoothProj gaussEE_phi_continuousOn gaussEE_maps.1
    gaussEE_psi_continuousOn gaussEE_maps.2.1 gaussEE_maps.2.2

end GaussianEETransfer


/-! ## Degree zero, and the statement `main` for every smooth projective curve (Claude)

`smoothProj_joinedIn`: a smooth projective variety is path-connected inside itself (each chart
image contains a path-connected neighbourhood, and the variety is connected).
`main_degreeZero`: every 0-chain in such an `X` is homologous in `X` to a multiple of one point,
and a point has `SmallSupport n 0`. With `OMA.HodgeTopSupport.topDegree` (@Baseball6438, degree
`2 d`) this gives `main_of_dim_le_one`: the body of `main` for every `X` of dimension at most one,
with no hypothesis beyond those of `main`. -/

section DegreeZero

variable {n d : ℕ}

/-- Near each of its points, a smooth projective variety is path-connected inside itself. -/
lemma dz_local_joined {X : Set (HSpace n)} (hX : SmoothProj n d X) {p : HSpace n}
    (hp : p ∈ X) : ∃ W : Set (HSpace n), IsOpen W ∧ p ∈ W ∧ ∀ q ∈ X ∩ W, JoinedIn X p q := by
  obtain ⟨-, -, hch⟩ := hX
  obtain ⟨U, V, g, h, hlift, hV, hpV, himg, hcont, hleft, -⟩ := hch p hp
  obtain ⟨hU, hgd, hgX⟩ := hlift
  have hpXV : p ∈ X ∩ V := ⟨hp, hpV⟩
  rw [← himg] at hpXV
  obtain ⟨u₀, hu₀, rfl⟩ := hpXV
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU u₀ hu₀
  obtain ⟨W', hW', hW'eq⟩ := continuousOn_iff'.1 hcont (Metric.ball u₀ ε) Metric.isOpen_ball
  have hfc : ContinuousOn (fun u => projPt (g u)) U := fun v hv =>
    (projPt_differentiableAt_gen (hgX v hv).1).continuousAt.comp_continuousWithinAt
      (hgd.continuousOn v hv)
  refine ⟨W' ∩ V, hW'.inter hV, ⟨?_, hpV⟩, ?_⟩
  · have hin : projPt (g u₀) ∈ h ⁻¹' Metric.ball u₀ ε ∩ (X ∩ V) := by
      refine ⟨?_, (hgX u₀ hu₀).2, hpV⟩
      rw [Set.mem_preimage, hleft u₀ hu₀]
      exact Metric.mem_ball_self hε
    rw [hW'eq] at hin
    exact hin.1
  · rintro q ⟨hqX, hqW', hqV⟩
    have hq : q ∈ (fun u => projPt (g u)) '' U := by rw [himg]; exact ⟨hqX, hqV⟩
    obtain ⟨u, hu, rfl⟩ := hq
    have hub : u ∈ Metric.ball u₀ ε := by
      have hin : projPt (g u) ∈ W' ∩ (X ∩ V) := ⟨hqW', hqX, hqV⟩
      rw [← hW'eq] at hin
      have h1 := hin.1
      rw [Set.mem_preimage, hleft u hu] at h1
      exact h1
    have hJ : JoinedIn (Metric.ball u₀ ε) u₀ u :=
      ((convex_ball u₀ ε).isPathConnected ⟨u₀, Metric.mem_ball_self hε⟩).joinedIn u₀
        (Metric.mem_ball_self hε) u hub
    refine (hJ.map_continuousOn (hfc.mono hball)).mono ?_
    rintro _ ⟨v, hv, rfl⟩
    exact (hgX v (hball hv)).2

/-- A smooth projective variety is path-connected inside itself. -/
theorem smoothProj_joinedIn {X : Set (HSpace n)} (hX : SmoothProj n d X) {x y : HSpace n}
    (hx : x ∈ X) (hy : y ∈ X) : JoinedIn X x y := by
  classical
  choose W hWo hpW hW using fun p : X => dz_local_joined hX p.2
  by_contra hxy
  let u : Set (HSpace n) := ⋃ p : {p : X // JoinedIn X x p}, W p.1
  let v : Set (HSpace n) := ⋃ p : {p : X // ¬ JoinedIn X x p}, W p.1
  have hcov : X ⊆ u ∪ v := fun q hq => by
    by_cases hj : JoinedIn X x q
    · exact Or.inl (Set.mem_iUnion.2 ⟨⟨⟨q, hq⟩, hj⟩, hpW _⟩)
    · exact Or.inr (Set.mem_iUnion.2 ⟨⟨⟨q, hq⟩, hj⟩, hpW _⟩)
  obtain ⟨z, hzX, hzu, hzv⟩ := hX.2.1.isPreconnected u v
    (isOpen_iUnion fun _ => hWo _) (isOpen_iUnion fun _ => hWo _) hcov
    ⟨x, hx, Set.mem_iUnion.2 ⟨⟨⟨x, hx⟩, JoinedIn.refl hx⟩, hpW _⟩⟩
    ⟨y, hy, Set.mem_iUnion.2 ⟨⟨⟨y, hy⟩, hxy⟩, hpW _⟩⟩
  obtain ⟨⟨p₁, hp₁⟩, hz₁⟩ := Set.mem_iUnion.1 hzu
  obtain ⟨⟨p₂, hp₂⟩, hz₂⟩ := Set.mem_iUnion.1 hzv
  exact hp₂ ((hp₁.trans (hW p₁ z ⟨hzX, hz₁⟩)).trans (hW p₂ z ⟨hzX, hz₂⟩).symm)

/-- A single point is a projective algebraic set of dimension zero. -/
theorem point_smallSupport {w : Fin (n + 1) → ℂ} (hw : w ≠ 0) :
    SmallSupport n 0 {projPt w} := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, w k ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  refine ⟨⟨Set.range fun ij : Fin (n + 1) × Fin (n + 1) =>
      MvPolynomial.C (w ij.2) * MvPolynomial.X ij.1 - MvPolynomial.C (w ij.1) * MvPolynomial.X ij.2,
    ?_, ?_⟩, fun _ => Pi.single k 1, ?_⟩
  · rintro _ ⟨ij, rfl⟩
    exact ⟨0 + 1, ((MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X _ _)).sub
      ((MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X _ _))⟩
  · intro x
    constructor
    · rintro rfl
      refine ⟨w, hw, rfl, ?_⟩
      rintro _ ⟨ij, rfl⟩
      simp only [map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      ring
    · rintro ⟨z, hz, rfl, hf⟩
      have hrel : ∀ i, w k * z i = w i * z k := fun i => by
        have h0 := hf _ ⟨(i, k), rfl⟩
        simp only [map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X] at h0
        exact sub_eq_zero.1 h0
      have hzk : z k ≠ 0 := by
        intro h0
        apply hz
        funext i
        have h1 := hrel i
        rw [h0, mul_zero] at h1
        exact (mul_eq_zero.1 h1).resolve_left hk
      have hzw : z = (z k / w k) • w := by
        funext i
        simp only [Pi.smul_apply, smul_eq_mul]
        field_simp
        linear_combination hrel i
      show projPt z = projPt w
      rw [hzw, ret_projPt_smul (div_ne_zero hzk hk)]
  · intro z hz hzX
    refine ⟨0, ?_⟩
    have hzk : z k ≠ 0 := by
      have he : projPt z = projPt w := hzX
      refine (cm_projPt_kk z k hz).1 ?_
      rw [he]
      exact (cm_projPt_kk w k hw).2 hk
    simpa [Pi.single_apply] using hzk

lemma dz_bary0_eq (t t' : BarySimplex 0) : t = t' := by
  have h : ∀ s : BarySimplex 0, s.val = fun _ => 1 := fun s => by
    have hs := s.property.2
    funext j
    rw [Fin.sum_univ_one] at hs
    rw [show j = 0 from Fin.fin_one_eq_zero j]
    exact hs
  exact Subtype.ext ((h t).trans (h t').symm)

/-- The 1-simplex running along a path. -/
noncomputable def dzPathSimplex {x y : HSpace n} (γ : Path x y) : Simplex 1 (HSpace n) :=
  ⟨fun t => γ.extend (t.val 1),
    γ.continuous_extend.comp ((continuous_apply 1).comp continuous_subtype_val)⟩

lemma dz_face_val (i : Fin 2) (t : BarySimplex 0) :
    (_root_.stdSimplex.map i.succAbove t).val 1 = if i = 0 then 1 else 0 := by
  have ht : t.val 0 = 1 := by
    have hs := t.property.2
    rw [Fin.sum_univ_one] at hs
    exact hs
  change (FunOnFinite.linearMap ℝ ℝ i.succAbove t.val) 1 = _
  rw [FunOnFinite.linearMap_apply_apply]
  fin_cases i
  · rw [Finset.sum_filter, Fin.sum_univ_one, if_pos (by decide), if_pos (by decide), ht]
  · simp

lemma dz_boundary_path {x y : HSpace n} (γ : Path x y) {s s₀ : Simplex 0 (HSpace n)}
    (hs : ∀ t, s t = y) (hs₀ : ∀ t, s₀ t = x) :
    boundary 0 (Finsupp.single (dzPathSimplex γ) (1 : ℚ)) =
      Finsupp.single s 1 - Finsupp.single s₀ 1 := by
  have h0 : simplexFace (dzPathSimplex γ) 0 = s := by
    refine ContinuousMap.ext fun t => ?_
    change γ.extend ((_root_.stdSimplex.map (Fin.succAbove 0) t).val 1) = s t
    rw [dz_face_val, if_pos rfl, Path.extend_one, hs]
  have h1 : simplexFace (dzPathSimplex γ) 1 = s₀ := by
    refine ContinuousMap.ext fun t => ?_
    change γ.extend ((_root_.stdSimplex.map (Fin.succAbove 1) t).val 1) = s₀ t
    rw [dz_face_val, if_neg (by decide), Path.extend_zero, hs₀]
  rw [boundary, Finsupp.linearCombination_single, one_smul, Fin.sum_univ_two, h0, h1]
  simp [sub_eq_add_neg, Finsupp.single_neg]

lemma dz_chainIn_sum {k : ℕ} {E ι : Type*} [TopologicalSpace E] {X : Set E} (S : Finset ι)
    (q : ι → ℚ) (f : ι → Simplex k E) (hf : ∀ i ∈ S, ∀ t, f i t ∈ X) :
    ChainIn X (∑ i ∈ S, q i • Finsupp.single (f i) (1 : ℚ)) := by
  classical
  intro s hs t
  by_contra hne
  apply hs
  rw [Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Finsupp.smul_apply, Finsupp.single_apply, if_neg, smul_zero]
  rintro rfl
  exact hne (hf i hi t)

/-- Degree zero: every 0-chain on a smooth projective variety is homologous in it to a multiple
of one point. -/
theorem main_degreeZero {X : Set (HSpace n)} (hX : SmoothProj n d X)
    (c : Chain 0 (HSpace n)) (hc : ChainIn X c) :
    ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n 0 Y ∧
      ∃ a : Chain 0 (HSpace n), ChainIn Y a ∧ IsCycle a ∧
        ∃ b : Chain 1 (HSpace n), ChainIn X b ∧ boundary 0 b = c - a := by
  classical
  obtain ⟨x₀, hx₀⟩ := hX.2.1.nonempty
  obtain ⟨E, -, hm⟩ := hX.1
  obtain ⟨w, hw, hwx, -⟩ := (hm x₀).1 hx₀
  let s₀ : Simplex 0 (HSpace n) := ContinuousMap.const _ x₀
  let pt : Simplex 0 (HSpace n) → HSpace n := fun s => s (_root_.stdSimplex.vertex 0)
  let σ : Simplex 0 (HSpace n) → Simplex 1 (HSpace n) := fun s =>
    if h : pt s ∈ X then dzPathSimplex (smoothProj_joinedIn hX hx₀ h).somePath
    else dzPathSimplex (Path.refl x₀)
  have hσX : ∀ s, pt s ∈ X → ∀ t, σ s t ∈ X := fun s h t => by
    simp only [σ, dif_pos h]
    exact (smoothProj_joinedIn hX hx₀ h).somePath_mem _
  have hσb : ∀ s, pt s ∈ X →
      boundary 0 (Finsupp.single (σ s) (1 : ℚ)) = Finsupp.single s 1 - Finsupp.single s₀ 1 :=
    fun s h => by
      simp only [σ, dif_pos h]
      exact dz_boundary_path _ (fun t => by rw [dz_bary0_eq t]) (fun _ => rfl)
  have hpt : ∀ s ∈ c.support, pt s ∈ X := fun s hs =>
    hc s (Finsupp.mem_support_iff.1 hs) _
  have hcsum : c = ∑ s ∈ c.support, c s • Finsupp.single s (1 : ℚ) := by
    conv_lhs => rw [← Finsupp.sum_single c]
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp [Finsupp.smul_single]
  refine ⟨{x₀}, Set.singleton_subset_iff.2 hx₀, ?_,
    ∑ s ∈ c.support, c s • Finsupp.single s₀ (1 : ℚ), ?_, trivial,
    ∑ s ∈ c.support, c s • Finsupp.single (σ s) (1 : ℚ), ?_, ?_⟩
  · rw [← hwx]
    exact point_smallSupport hw
  · exact dz_chainIn_sum _ _ _ fun _ _ _ => rfl
  · exact dz_chainIn_sum _ _ _ fun s hs t => hσX s (hpt s hs) t
  · have key : c - ∑ s ∈ c.support, c s • Finsupp.single s₀ (1 : ℚ) =
        ∑ s ∈ c.support, (c s • Finsupp.single s (1 : ℚ) - c s • Finsupp.single s₀ (1 : ℚ)) := by
      rw [Finset.sum_sub_distrib, ← hcsum]
    rw [key, map_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [map_smul, hσb s (hpt s hs), smul_sub]

/-- The statement `main` holds for every smooth projective variety of dimension at most one. -/
theorem main_of_dim_le_one :
    ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X → d ≤ 1 →
    ∀ k : ℕ, k ≤ d →
    ∀ c : Chain (2 * k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
    (∀ ω : AmbientForm (HSpace n) (2 * k), OffDiagonalTest X d k ω → period ω c = 0) →
    ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n k Y ∧
      ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
        ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a := by
  intro n d X hX hd k hk c hc _ hcy _
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hk.trans hd) with rfl | rfl
  · exact main_degreeZero hX c hc
  · obtain rfl : d = 1 := le_antisymm hd hk
    exact OMA.HodgeTopSupport.topDegree hX c hc hcy

/-- The statement `main` in degree zero, for every smooth projective variety. -/
theorem main_of_k_eq_zero :
    ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
    ∀ c : Chain (2 * 0) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
    (∀ ω : AmbientForm (HSpace n) (2 * 0), OffDiagonalTest X d 0 ω → period ω c = 0) →
    ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n 0 Y ∧
      ∃ a : Chain (2 * 0) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
        ∃ b : Chain (2 * 0 + 1) (HSpace n), ChainIn X b ∧ boundary (2 * 0) b = c - a :=
  fun _ _ _ hX c hc _ _ _ => main_degreeZero hX c hc

end DegreeZero


/-! ## The statement `main` in degree 2 on every `CP^n`, and completely on `CP^2` (Claude)

`pn_homologous_to_line`: every smooth 2-cycle on `CP^(n+1)` is homologous in `CP^(n+1)` to a
cycle on the line `pnLine n = {z_2 = ... = 0}`. The homotopy is the one of `dri_deg2_Pn`:
a straight-line homotopy onto a projective line, followed by the block embedding of `CP^1`.
`pnLine_smallSupport`: that line has `SmallSupport _ 1`.
`main_Pn_deg2`: the body of `main` for `X = CP^(n+1)` and `k = 1` (no period hypothesis is
needed: every degree-2 class on `CP^n` is algebraic). `main_CP2`: the body of `main` for `CP^2`
in every degree, with `main_degreeZero` for `k = 0` and `topDegree` (@Baseball6438) for `k = 2`. -/

section PnMainDeg2

/-- The projective line `{z_2 = ... = z_(n+1) = 0}` in `CP^(n+1)`. -/
def pnLine (n : ℕ) : Set (HSpace (n + 1)) :=
  {P | ∃ z : Fin (n + 2) → ℂ, z ≠ 0 ∧ projPt z = P ∧ ∀ i : Fin (n + 2), 2 ≤ i.val → z i = 0}

lemma pnLine_subset (n : ℕ) : pnLine n ⊆ Pn (n + 1) := by
  rintro _ ⟨z, hz, rfl, -⟩
  exact ⟨z, hz, rfl⟩

lemma pnF_mem_pnLine {n : ℕ} {Q : HSpace 1} (hQ : Q ∈ CP1) : pnF n Q ∈ pnLine n := by
  obtain ⟨w, hw, rfl⟩ := hQ
  change pnEmb (n + 1) (projPt w) ∈ pnLine n
  rw [pnEmb_projPt]
  refine ⟨pnVec (pnB (n + 1)) w, ?_, rfl, fun i hi => ?_⟩
  · intro h0
    apply hw
    funext a
    fin_cases a
    · have h := congrFun h0 ⟨0, by omega⟩
      rw [pnVec_B] at h
      simpa using h
    · have h := congrFun h0 ⟨1, by omega⟩
      rw [pnVec_B] at h
      simpa using h
  · rw [pnVec_B, if_neg (by omega), if_neg (by omega)]

/-- The coordinate line has the required small support. -/
theorem pnLine_smallSupport (n : ℕ) : SmallSupport (n + 1) 1 (pnLine n) := by
  classical
  refine ⟨⟨Set.range fun i : {i : Fin (n + 2) // 2 ≤ i.val} => MvPolynomial.X i.val, ?_, ?_⟩,
    fun j => Pi.single ⟨j.val, by omega⟩ 1, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨1, MvPolynomial.isHomogeneous_X _ _⟩
  · intro x
    constructor
    · rintro ⟨z, hz, rfl, h⟩
      refine ⟨z, hz, rfl, ?_⟩
      rintro _ ⟨i, rfl⟩
      rw [MvPolynomial.eval_X]
      exact h i.val i.property
    · rintro ⟨z, hz, rfl, h⟩
      refine ⟨z, hz, rfl, fun i hi => ?_⟩
      have h0 := h _ ⟨⟨i, hi⟩, rfl⟩
      rwa [MvPolynomial.eval_X] at h0
  · intro z hz hzY
    obtain ⟨w, hw, hwz, hw0⟩ := hzY
    have hzero : ∀ i : Fin (n + 2), 2 ≤ i.val → z i = 0 := fun i hi => by
      by_contra hzi
      have h1 := (cm_projPt_kk z i hz).2 hzi
      rw [← hwz] at h1
      exact (cm_projPt_kk w i hw).1 h1 (hw0 i hi)
    obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
      by_contra! h
      exact hz (funext h)
    have hlt : i.val < 2 := by
      by_contra hge
      exact hi (hzero i (by omega))
    refine ⟨⟨i.val, hlt⟩, ?_⟩
    have hidx : (⟨i.val, by omega⟩ : Fin (n + 2)) = i := Fin.ext rfl
    simpa [Pi.single_apply, hidx] using hi

/-- Every smooth 2-cycle on `CP^(n+1)` is homologous in `CP^(n+1)` to a cycle on a line. -/
theorem pn_homologous_to_line {n : ℕ} {c : Chain 2 (HSpace (n + 1))}
    (hcX : ChainIn (Pn (n + 1)) c) (hcS : IsSmoothChain c) (hcC : boundary 1 c = 0) :
    ∃ a : Chain 2 (HSpace (n + 1)), ChainIn (pnLine n) a ∧ boundary 1 a = 0 ∧
      ∃ b : Chain 3 (HSpace (n + 1)), ChainIn (Pn (n + 1)) b ∧ boundary 2 b = c - a := by
  have hCc := pn_chainIn_carrier c
  have hCz : ∀ P ∈ OMA.HodgeChainAvoidance.carrier (j := 2) c,
      ∃ z : Fin (n + 2) → ℂ, z ≠ 0 ∧ projPt z = P := by
    rintro P ⟨⟨s, hs⟩, t, rfl⟩
    exact hcX s (Finsupp.mem_support_iff.1 hs) t
  obtain ⟨L, hd, hLz⟩ := pn_exists_centre (c := c) hcS
  have hKz : ∀ z : Fin (n + 2) → ℂ, z ≠ 0 → projPt z ∈ OMA.HodgeChainAvoidance.carrier (j := 2) c →
      pnVec (pnK L) z ≠ 0 := fun z hz hzC hK => hLz z hz hzC (pnK_vec_eq_zero hd hK)
  obtain ⟨δ, hδ, hδone, hb1, hb2⟩ := pn_exists_delta hcX hd hKz
  have hH0 : ∀ P ∈ OMA.HodgeChainAvoidance.carrier (j := 2) c,
      homotopyAt (pnHom L hδ) 0 P = ContinuousMap.id _ P := by
    intro P hP
    obtain ⟨z, hz, rfl⟩ := hCz P hP
    exact pnHom_zero hδ hδone hz
  have hHt : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ P ∈ OMA.HodgeChainAvoidance.carrier (j := 2) c,
      pnHom L hδ (t, P) ∈ Pn (n + 1) := by
    intro t ht P hP
    obtain ⟨z, hz, rfl⟩ := hCz P hP
    exact pnHom_mem hδ hd hz (hKz z hz hP) (hb1 t ht z hz hP)
  have hH1 : ∀ P ∈ OMA.HodgeChainAvoidance.carrier (j := 2) c,
      homotopyAt (pnHom L hδ) 1 P = (pnF n).comp (pnG L hδ) P := by
    intro P hP
    obtain ⟨z, hz, rfl⟩ := hCz P hP
    exact pnHom_one hδ hz (hb1 1 ⟨zero_le_one, le_rfl⟩ z hz hP) (hb2 z hz hP)
  have hg : ∀ P ∈ OMA.HodgeChainAvoidance.carrier (j := 2) c, pnG L hδ P ∈ CP1 := by
    intro P hP
    obtain ⟨z, hz, rfl⟩ := hCz P hP
    exact pnG_mem hδ hz (hKz z hz hP) (hb2 z hz hP)
  have hcy : IsCycle c := hcC
  have hPr := boundary_prism_of_isCycle (pnHom L hδ) hcy
  have h0 : pushChain (homotopyAt (pnHom L hδ) 0) c = c := by
    rw [pn_pushChain_congr hH0 hCc, pushChain_id]
  have h1 : pushChain (homotopyAt (pnHom L hδ) 1) c =
      pushChain (pnF n) (pushChain (pnG L hδ) c) := by
    rw [pn_pushChain_congr hH1 hCc, pushChain_comp]
  have hPrX : ChainIn (Pn (n + 1)) (prism (pnHom L hδ) c) := chainIn_prism _ hHt hCc
  have hc1X : ChainIn CP1 (pushChain (pnG L hδ) c) :=
    chainIn_pushChain _ (fun P hP => hg P hP) hCc
  refine ⟨pushChain (pnF n) (pushChain (pnG L hδ) c),
    chainIn_pushChain _ (fun Q hQ => pnF_mem_pnLine hQ) hc1X, ?_,
    -prism (pnHom L hδ) c, ?_, ?_⟩
  · rw [boundary_pushChain, boundary_pushChain, hcC, map_zero, map_zero]
  · intro s hs t
    exact hPrX s (by simpa using hs) t
  · rw [map_neg, hPr, h1, h0, neg_sub]

/-- The statement `main` for `X = CP^(n+1)` and `k = 1`. -/
theorem main_Pn_deg2 {n : ℕ} (c : Chain (2 * 1) (HSpace (n + 1)))
    (hcX : ChainIn (Pn (n + 1)) c) (hcS : IsSmoothChain c) (hcy : IsCycle c) :
    ∃ Y : Set (HSpace (n + 1)), Y ⊆ Pn (n + 1) ∧ SmallSupport (n + 1) 1 Y ∧
      ∃ a : Chain (2 * 1) (HSpace (n + 1)), ChainIn Y a ∧ IsCycle a ∧
        ∃ b : Chain (2 * 1 + 1) (HSpace (n + 1)), ChainIn (Pn (n + 1)) b ∧
          boundary (2 * 1) b = c - a := by
  obtain ⟨a, haY, haC, b, hbX, hb⟩ := pn_homologous_to_line hcX hcS hcy
  exact ⟨pnLine n, pnLine_subset n, pnLine_smallSupport n, a, haY, haC, b, hbX, hb⟩

/-- The statement `main` for `X = CP^2`, in every degree. -/
theorem main_CP2 :
    SmoothProj 2 2 (Pn 2) → ∀ k : ℕ, k ≤ 2 →
    ∀ c : Chain (2 * k) (HSpace 2), ChainIn (Pn 2) c → IsSmoothChain c → IsCycle c →
    (∀ ω : AmbientForm (HSpace 2) (2 * k), OffDiagonalTest (Pn 2) 2 k ω → period ω c = 0) →
    ∃ Y : Set (HSpace 2), Y ⊆ Pn 2 ∧ SmallSupport 2 k Y ∧
      ∃ a : Chain (2 * k) (HSpace 2), ChainIn Y a ∧ IsCycle a ∧
        ∃ b : Chain (2 * k + 1) (HSpace 2), ChainIn (Pn 2) b ∧ boundary (2 * k) b = c - a := by
  intro hX k hk
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
  · intro c hc _ _ _
    exact main_degreeZero hX c hc
  · intro c hc hS hcy _
    exact main_Pn_deg2 (n := 1) c hc hS hcy
  · intro c hc _ hcy _
    exact OMA.HodgeTopSupport.topDegree hX c hc hcy

end PnMainDeg2

end OMA.HodgeStokesBridge
