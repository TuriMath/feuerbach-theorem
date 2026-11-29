import Mathlib

/-!
# Feuerbach's theorem: statement B (Gauss, elementary coordinate phrasing)

Source (Wikipedia, "Feuerbach point"; Wiedijk's 100 Theorems, item 29):

> In the geometry of triangles, the incircle and nine-point circle of a non-equilateral triangle
> are internally tangent to each other at the Feuerbach point of the triangle. [...]
> Feuerbach's theorem, published by Feuerbach in 1822, states more generally that the nine-point
> circle is tangent to the three excircles of the triangle as well as its incircle.
>
> In an equilateral triangle, the nine-point circle is the same as the incircle, and the Feuerbach
> point is therefore not defined.

This file avoids Mathlib's simplex API on purpose and works in plain Cartesian coordinates:
points are pairs `(x, y) : ℝ × ℝ`, and every geometric notion is a polynomial identity or sign
condition on coordinates. (We never use `dist` on `ℝ × ℝ`, which is the sup metric.)

## Mapping, source → Lean
* "triangle" (nondegenerate, in the Euclidean plane) → `A B C : ℝ × ℝ` with `cross A B C ≠ 0`
  (twice the signed area is nonzero, i.e. the vertices are not collinear).
* "the nine-point circle" → any `(N, ρ)` with `IsNinePointCircle A B C N ρ`: the circle through
  the three side midpoints. Three non-collinear points lie on exactly one circle, so this is *the*
  nine-point circle (by the classical theorem, it is the circle through the midpoints).
* "its incircle" → any `(I, r)` with `IsIncircle A B C I r`: `r > 0`, the circle is tangent to
  the three side lines (distance from `I` to each line equals `r`), and `I` is strictly inside the
  triangle. Exactly one such circle exists: the incircle.
* "the three excircles" → `IsExcircle A B C P r` (opposite `A`), `IsExcircle B C A P r`
  (opposite `B`), `IsExcircle C A B P r` (opposite `C`): `r > 0`, tangent to the three side lines,
  centre on the far side of the opposite side from the vertex, and on the same side as the
  triangle for the two other side lines. Exactly one such circle exists for each vertex.
* "tangent" → `Tangent`: the two circles have exactly one common point (`∃!`).
* "internally tangent" → `InternallyTangent`: `Tangent` and |centre distance| = |difference of
  radii|, stated squared: `sqDist c₁ c₂ = (r₁ - r₂)^2`.
* "non-equilateral" → `¬ Equilateral A B C`, where `Equilateral` means |AB| = |BC| = |CA|.
* "states more generally that the nine-point circle is tangent to the three excircles" → the three
  excircle conjuncts hold for every nondegenerate triangle, equilateral or not.
* "In an equilateral triangle ... the Feuerbach point is therefore not defined" → the incircle
  conjunct carries the hypothesis `¬ Equilateral A B C` (only that conjunct).
* "at the Feuerbach point" → the Feuerbach point *is* the unique common point given by `∃!`; it
  has no other independent definition in the quote, so no separate claim is made about it.
-/

namespace TuriMath.Feuerbach.B

/-- Squared Euclidean distance between two points of the plane. -/
def sqDist (p q : ℝ × ℝ) : ℝ := (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

/-- Twice the signed area of the triangle `o p q` (positive when `o, p, q` is counter-clockwise). -/
def cross (o p q : ℝ × ℝ) : ℝ := (p.1 - o.1) * (q.2 - o.2) - (q.1 - o.1) * (p.2 - o.2)

/-- Midpoint of a segment. -/
noncomputable def mid (p q : ℝ × ℝ) : ℝ × ℝ := ((p.1 + q.1) / 2, (p.2 + q.2) / 2)

/-- `X` lies on the circle with centre `c` and radius `r`. -/
def OnCircle (X c : ℝ × ℝ) (r : ℝ) : Prop := sqDist X c = r ^ 2

/-- The circle with centre `c` and radius `r` touches the line through `u ≠ v`:
distance from `c` to the line, `|cross u v c| / |uv|`, equals `r` (stated squared, `r > 0`). -/
def TouchesLine (c : ℝ × ℝ) (r : ℝ) (u v : ℝ × ℝ) : Prop :=
  cross u v c ^ 2 = r ^ 2 * sqDist u v

/-- `(N, ρ)` is the nine-point circle of `ABC`: the circle through the three side midpoints. -/
def IsNinePointCircle (A B C N : ℝ × ℝ) (ρ : ℝ) : Prop :=
  0 < ρ ∧ OnCircle (mid B C) N ρ ∧ OnCircle (mid C A) N ρ ∧ OnCircle (mid A B) N ρ

/-- `(I, r)` is the incircle of `ABC`: tangent to all three side lines, centre strictly inside.
"Inside" = each signed area with one vertex replaced by `I` has the sign of `ABC`. -/
def IsIncircle (A B C I : ℝ × ℝ) (r : ℝ) : Prop :=
  0 < r ∧ TouchesLine I r B C ∧ TouchesLine I r C A ∧ TouchesLine I r A B ∧
    0 < cross A B C * cross I B C ∧ 0 < cross A B C * cross A I C ∧ 0 < cross A B C * cross A B I

/-- `(P, r)` is the excircle of `ABC` opposite the vertex `A`: tangent to all three side lines,
with centre across line `BC` from `A`, on `C`'s side of line `AB` and on `B`'s side of line `CA`. -/
def IsExcircle (A B C P : ℝ × ℝ) (r : ℝ) : Prop :=
  0 < r ∧ TouchesLine P r B C ∧ TouchesLine P r C A ∧ TouchesLine P r A B ∧
    cross A B C * cross P B C < 0 ∧ 0 < cross A B C * cross A P C ∧ 0 < cross A B C * cross A B P

/-- Two circles are tangent: they have exactly one point in common. -/
def Tangent (c₁ : ℝ × ℝ) (r₁ : ℝ) (c₂ : ℝ × ℝ) (r₂ : ℝ) : Prop :=
  ∃! X : ℝ × ℝ, OnCircle X c₁ r₁ ∧ OnCircle X c₂ r₂

/-- Internally tangent: tangent, and the distance between centres is the difference of radii. -/
def InternallyTangent (c₁ : ℝ × ℝ) (r₁ : ℝ) (c₂ : ℝ × ℝ) (r₂ : ℝ) : Prop :=
  Tangent c₁ r₁ c₂ r₂ ∧ sqDist c₁ c₂ = (r₁ - r₂) ^ 2

/-- All three sides have the same length. -/
def Equilateral (A B C : ℝ × ℝ) : Prop :=
  sqDist A B = sqDist B C ∧ sqDist B C = sqDist C A

/-- **Feuerbach's theorem.** For every nondegenerate triangle `ABC` with nine-point circle `(N, ρ)`:
the nine-point circle is tangent to each of the three excircles, and, if the triangle is not
equilateral, it is internally tangent to the incircle. -/
def Statement : Prop :=
  ∀ A B C : ℝ × ℝ, cross A B C ≠ 0 →
    ∀ N : ℝ × ℝ, ∀ ρ : ℝ, IsNinePointCircle A B C N ρ →
      (∀ P r, IsExcircle A B C P r → Tangent N ρ P r) ∧
      (∀ P r, IsExcircle B C A P r → Tangent N ρ P r) ∧
      (∀ P r, IsExcircle C A B P r → Tangent N ρ P r) ∧
      (¬ Equilateral A B C → ∀ I r, IsIncircle A B C I r → InternallyTangent N ρ I r)

/-! ## Sanity section

Concrete triangle: the 3-4-5 right triangle `A = (0,0)`, `B = (4,0)`, `C = (0,3)`.
Here `cross A B C = 12`, area 6, semiperimeter 6.
* nine-point circle: midpoints `(2,0)`, `(0,3/2)`, `(2,3/2)`; centre `(1,3/4)`, radius `5/4`.
* incircle: `r = area / s = 1`, centre `(1,1)`.
* excircles: opposite `A`: `r = 6/(6-5) = 6`, centre `(6,6)`; opposite `B`: `r = 6/(6-3) = 2`,
  centre `(-2,2)`; opposite `C`: `r = 6/(6-4) = 3`, centre `(3,-3)`.
So all hypotheses of `Statement` can hold at once, and the conclusion checks out numerically:
`|N I|² = 1/16 = (5/4 - 1)²` (internal), `|N P_A|² = 841/16 = (5/4 + 6)²` (external), etc.
-/

section Sanity

/-- The triangle is nondegenerate: for (0,0),(4,0),(0,3) twice the area is 12. -/
example : cross (0, 0) (4, 0) (0, 3) = 12 := by norm_num [cross]

example : IsNinePointCircle (0, 0) (4, 0) (0, 3) (1, 3 / 4) (5 / 4) := by
  refine ⟨by norm_num, ?_, ?_, ?_⟩ <;> norm_num [OnCircle, sqDist, mid]

example : IsIncircle (0, 0) (4, 0) (0, 3) (1, 1) 1 := by
  refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [TouchesLine, cross, sqDist]

/-- Excircle opposite `A = (0,0)`: centre `(6,6)`, radius 6. -/
example : IsExcircle (0, 0) (4, 0) (0, 3) (6, 6) 6 := by
  refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [TouchesLine, cross, sqDist]

/-- Excircle opposite `B = (4,0)`: centre `(-2,2)`, radius 2. -/
example : IsExcircle (4, 0) (0, 3) (0, 0) (-2, 2) 2 := by
  refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [TouchesLine, cross, sqDist]

/-- Excircle opposite `C = (0,3)`: centre `(3,-3)`, radius 3. -/
example : IsExcircle (0, 3) (0, 0) (4, 0) (3, -3) 3 := by
  refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [TouchesLine, cross, sqDist]

/-- 3-4-5 is not equilateral (|AB|² = 16, |BC|² = 25). -/
example : ¬ Equilateral (0, 0) (4, 0) (0, 3) := by
  norm_num [Equilateral, sqDist]

/-- The incircle predicate pins down the real incircle: for 3-4-5 it forces centre `(1,1)`, `r = 1`.
(So `IsIncircle` is not a loose "some circle with this property".) -/
example (I : ℝ × ℝ) (r : ℝ) (h : IsIncircle (0, 0) (4, 0) (0, 3) I r) : I = (1, 1) ∧ r = 1 := by
  obtain ⟨x, y⟩ := I
  obtain ⟨hr, h1, h2, h3, s1, s2, s3⟩ := h
  simp only [TouchesLine, cross, sqDist] at h1 h2 h3 s1 s2 s3
  norm_num at h1 h2 h3 s1 s2 s3
  -- line AB is y = 0, line CA is x = 0, inside means x, y > 0, so x = y = r
  have hy : y = r := by nlinarith [sq_nonneg (y - r), sq_nonneg (y + r)]
  have hx : x = r := by nlinarith [sq_nonneg (x - r), sq_nonneg (x + r)]
  rw [hx, hy] at h1 s1 ⊢
  -- line BC: (12 - 3r - 4r)² = 25 r², with 12 - 7r > 0 inside, so 12 - 7r = 5r
  have : r = 1 := by nlinarith [sq_nonneg (12 - 7 * r - 5 * r), sq_nonneg (12 - 7 * r + 5 * r)]
  exact ⟨by rw [this], this⟩

/-- Distance part of internal tangency on 3-4-5: `|N I|² = (ρ - r)²`, i.e. `1/16 = (5/4 - 1)²`. -/
example : sqDist (1, 3 / 4) (1, 1) = (5 / 4 - 1 : ℝ) ^ 2 := by norm_num [sqDist]

/-- The tangency part for the incircle on 3-4-5: exactly one common point, `(1, 2)`. -/
example : Tangent (1, 3 / 4) (5 / 4) (1, 1) 1 := by
  refine ⟨(1, 2), by norm_num [OnCircle, sqDist], ?_⟩
  rintro ⟨x, y⟩ ⟨h1, h2⟩
  simp only [OnCircle, sqDist] at h1 h2
  -- subtracting the two circle equations gives y = 2
  have hy : y = 2 := by nlinarith
  subst hy
  have hx : x = 1 := by nlinarith [sq_nonneg (x - 1)]
  rw [hx]

/-- External tangency to the excircle opposite `A` on 3-4-5: `|N P_A|² = (5/4 + 6)²`. -/
example : sqDist (1, 3 / 4) (6, 6) = (5 / 4 + 6 : ℝ) ^ 2 := by norm_num [sqDist]

/-- Why the equilateral case is excluded: for the equilateral triangle with vertices
`(0,0)`, `(2,0)`, `(1,√3)` the nine-point circle and incircle coincide (centre `(1, √3/3)`,
radius `√3/3`), so they share more than one point and are not tangent. -/
example : ¬ Tangent (1, Real.sqrt 3 / 3) (Real.sqrt 3 / 3) (1, Real.sqrt 3 / 3) (Real.sqrt 3 / 3) := by
  rintro ⟨X, _, hX⟩
  have h3 : (0 : ℝ) < Real.sqrt 3 := by positivity
  have e1 := hX (1 + Real.sqrt 3 / 3, Real.sqrt 3 / 3) ⟨by simp [OnCircle, sqDist], by simp [OnCircle, sqDist]⟩
  have e2 := hX (1 - Real.sqrt 3 / 3, Real.sqrt 3 / 3) ⟨by simp [OnCircle, sqDist], by simp [OnCircle, sqDist]⟩
  have := e1.trans e2.symm
  simp only [Prod.mk.injEq] at this
  linarith [this.1]

end Sanity

end TuriMath.Feuerbach.B
