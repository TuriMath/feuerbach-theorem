import Mathlib

/-!
# Feuerbach's theorem: statement A (Noether)

Source: Wikipedia, "Feuerbach point" (lead and "Construction", copied 2026-11-29);
Wiedijk, *Formalizing 100 Theorems*, item 29. Issue TuriMath/feuerbach-theorem#1.
-/

namespace TuriMath.Feuerbach.A

open EuclideanGeometry

/-- Two circles are tangent: they have exactly one point in common. -/
def Tangent {P : Type} [MetricSpace P] (s₁ s₂ : Sphere P) : Prop :=
  ∃! p : P, p ∈ s₁ ∧ p ∈ s₂

/-- Two circles are internally tangent: they are tangent, and the distance between the
centres equals the difference of the radii. -/
def InternallyTangent {P : Type} [MetricSpace P] (s₁ s₂ : Sphere P) : Prop :=
  Tangent s₁ s₂ ∧ dist s₁.center s₂.center = |s₁.radius - s₂.radius|

/-- **Feuerbach's theorem.**

Mapping from the source quote to the Lean:
* "the geometry of triangles" / Euclidean plane → `P` a Euclidean affine space over `V` with
  `Module.finrank ℝ V = 2` (so a `Sphere P` is a circle).
* "triangle" (nondegenerate) → `t : Affine.Triangle ℝ P`; Mathlib's triangles have affinely
  independent vertices, i.e. are not collinear.
* "nine-point circle" → `t.ninePointCircle` (Mathlib's definition).
* "incircle" → `t.insphere` (Mathlib's insphere, i.e. `t.exsphere ∅`).
* "the three excircles" → `t.exsphere {i}` for `i : Fin 3`, Mathlib's exsphere opposite vertex
  `i` (on the far side of the side opposite `i`).
* "the nine-point circle is tangent to the three excircles" → part 1: for every `i`,
  `Tangent t.ninePointCircle (t.exsphere {i})`; tangent = exactly one common point (issue notes).
  The source does not say internal/external here, so none is asserted.
* "the incircle and nine-point circle of a non-equilateral triangle are internally tangent" →
  part 2: `¬ t.Equilateral → InternallyTangent t.insphere t.ninePointCircle`, with
  internally tangent = exactly one common point and `dist` of centres = `|r₁ - r₂|` (issue notes).
  `Affine.Simplex.Equilateral` is Mathlib's "all edge lengths equal".
* "In an equilateral triangle … not defined" → the equilateral case is excluded from part 2
  only; part 1 holds for every triangle.
* "at the Feuerbach point" → the Feuerbach point is *defined* as this unique tangency point, so it
  adds no content beyond the `∃!` in `Tangent`.

Choices: `ℝ` scalars (Euclidean geometry); `V P : Type` (universe 0) rather than
universe-polymorphic, since the universe carries no geometric content; any 2-dimensional
Euclidean affine space rather than only `EuclideanSpace ℝ (Fin 2)`, following Mathlib's style.
-/
def Statement : Prop :=
  ∀ (V P : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
    [NormedAddTorsor V P] [Fact (Module.finrank ℝ V = 2)] (t : Affine.Triangle ℝ P),
    (∀ i : Fin 3, Tangent t.ninePointCircle (t.exsphere {i})) ∧
    (¬ t.Equilateral → InternallyTangent t.insphere t.ninePointCircle)

/-! ## Sanity section

Hypotheses of `Statement`: a 2-dimensional Euclidean plane, a nondegenerate triangle in it
(part 1), and that triangle being non-equilateral (part 2). They can all hold at once: the
triangle (0,0), (1,0), (0,2) in `EuclideanSpace ℝ (Fin 2)` has sides 1, 2, √5.
-/

/-- The plane `EuclideanSpace ℝ (Fin 2)` satisfies the dimension hypothesis. -/
instance sanity_fact : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The vertices (0,0), (1,0), (0,2). -/
noncomputable def sanityPts : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[0, 0], !₂[1, 0], !₂[0, 2]]

lemma sanityPts_indep : AffineIndependent ℝ sanityPts := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw hv i
  rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw (0 : EuclideanSpace ℝ (Fin 2)),
    Finset.weightedVSubOfPoint_apply] at hv
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hv
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hv
  simp [Fin.sum_univ_three, sanityPts] at h0 h1 hw
  fin_cases i <;> simp <;> linarith

/-- The sanity triangle. -/
noncomputable def sanityTri : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ⟨sanityPts, sanityPts_indep⟩

/-- All hypotheses hold at once: a nondegenerate triangle in a 2-dimensional Euclidean plane
that is not equilateral (its sides from vertex 0 have lengths 1 and 2). -/
example : ∃ (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))), ¬ t.Equilateral := by
  refine ⟨sanityTri, ?_⟩
  rintro ⟨r, hr⟩
  have h01 := hr 0 1 (by decide)
  have h02 := hr 0 2 (by decide)
  simp [sanityTri, sanityPts, EuclideanSpace.dist_eq, Fin.sum_univ_two] at h01 h02
  rw [← h02] at h01
  norm_num at h01

end TuriMath.Feuerbach.A
