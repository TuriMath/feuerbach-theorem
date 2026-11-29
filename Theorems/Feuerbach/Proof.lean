import Mathlib
import Theorems.Feuerbach.A
import Theorems.Feuerbach.Equiv

/-!
# Feuerbach's theorem: proof (Euler)

We prove statement B (plane coordinates) and transfer it to statement A with the locked
equivalence `TuriMath.Feuerbach.equiv`.

The heart is the distance formula `|N P|² = (ρ - σ r)²` between the nine-point centre `N`
(radius `ρ`) and the centre `P` of a circle touching the three side lines with sign pattern
`(ea, eb, ec)` (radius `r`, `σ = ea·eb·ec`): `σ = 1` is the incircle, `σ = -1` an excircle.
With signed side lengths `α = ea·a`, `β = eb·b`, `γ = ec·c` and `S = α + β + γ`,
`P = (αA + βB + γC)/S`, `r = |D|/S`, `ρ = abc/(4|D|)`, and the formula becomes the polynomial
identity `key` modulo `α² = a²`, `β² = b²`, `γ² = c²` (certificate found with a CAS).
Tangency then follows from `tangent_of_dist`: two circles whose centre distance is `k ≠ 0` with
`r₂² = (r₁ - k)²` meet in exactly one point.  For the incircle, `ρ ≠ r` unless the triangle is
equilateral (Heron + `(x+y)(y+z)(z+x) ≥ 8xyz`).
-/

namespace TuriMath.Feuerbach.ProofAux

open TuriMath.Feuerbach.B TuriMath.Feuerbach.Equiv

lemma key (u1 u2 v1 v2 al be ga : ℝ) (h1 : al ^ 2 = (u1 - v1) ^ 2 + (u2 - v2) ^ 2)
    (h2 : be ^ 2 = v1 ^ 2 + v2 ^ 2) (h3 : ga ^ 2 = u1 ^ 2 + u2 ^ 2) :
    ((al + be + ga) * (2 * (u1 * v2 - u2 * v1) * (u1 + v1) -
        ((u1 ^ 2 + u2 ^ 2) * v2 - (v1 ^ 2 + v2 ^ 2) * u2)) -
      4 * (u1 * v2 - u2 * v1) * (be * u1 + ga * v1)) ^ 2 +
    ((al + be + ga) * (2 * (u1 * v2 - u2 * v1) * (u2 + v2) -
        ((v1 ^ 2 + v2 ^ 2) * u1 - (u1 ^ 2 + u2 ^ 2) * v1)) -
      4 * (u1 * v2 - u2 * v1) * (be * u2 + ga * v2)) ^ 2 =
    (al * be * ga) ^ 2 * (al + be + ga) ^ 2 -
      8 * (al * be * ga) * (al + be + ga) * (u1 * v2 - u2 * v1) ^ 2 +
      16 * (u1 * v2 - u2 * v1) ^ 4 := by
  linear_combination (-al^2*be^2*ga^2 - 2*al*be^3*ga^2 - 2*al*be^2*ga^3 - be^4*ga^2 - 2*be^3*ga^3 - be^2*ga^4 - be^2*ga^2*u1^2 + 2*be^2*ga^2*u1*v1 - be^2*ga^2*u2^2 + 2*be^2*ga^2*u2*v2 - be^2*ga^2*v1^2 - be^2*ga^2*v2^2 + 8*be*ga*u1^2*v2^2 - 16*be*ga*u1*u2*v1*v2 + 8*be*ga*u2^2*v1^2 + u1^4*v1^2 + u1^4*v2^2 - 2*u1^3*v1^3 + 6*u1^3*v1*v2^2 + 2*u1^2*u2^2*v1^2 + 2*u1^2*u2^2*v2^2 - 18*u1^2*u2*v1^2*v2 + 6*u1^2*u2*v2^3 + u1^2*v1^4 + 2*u1^2*v1^2*v2^2 + u1^2*v2^4 + 6*u1*u2^2*v1^3 - 18*u1*u2^2*v1*v2^2 + u2^4*v1^2 + u2^4*v2^2 + 6*u2^3*v1^2*v2 - 2*u2^3*v2^3 + u2^2*v1^4 + 2*u2^2*v1^2*v2^2 + u2^2*v2^4) * h1 +
    (-2*al*be*ga^2*u1^2 + 4*al*be*ga^2*u1*v1 - 2*al*be*ga^2*u2^2 + 4*al*be*ga^2*u2*v2 - 2*al*be*ga^2*v1^2 - 2*al*be*ga^2*v2^2 - 2*al*ga^3*u1^2 + 4*al*ga^3*u1*v1 - 2*al*ga^3*u2^2 + 4*al*ga^3*u2*v2 - 2*al*ga^3*v1^2 - 2*al*ga^3*v2^2 + 8*al*ga*u1^2*v2^2 - 16*al*ga*u1*u2*v1*v2 + 8*al*ga*u2^2*v1^2 - be^2*ga^2*u1^2 + 2*be^2*ga^2*u1*v1 - be^2*ga^2*u2^2 + 2*be^2*ga^2*u2*v2 - be^2*ga^2*v1^2 - be^2*ga^2*v2^2 - 2*be*ga^3*u1^2 + 4*be*ga^3*u1*v1 - 2*be*ga^3*u2^2 + 4*be*ga^3*u2*v2 - 2*be*ga^3*v1^2 - 2*be*ga^3*v2^2 - ga^4*u1^2 + 2*ga^4*u1*v1 - ga^4*u2^2 + 2*ga^4*u2*v2 - ga^4*v1^2 - ga^4*v2^2 - ga^2*u1^4 + 4*ga^2*u1^3*v1 - 2*ga^2*u1^2*u2^2 + 4*ga^2*u1^2*u2*v2 - 7*ga^2*u1^2*v1^2 - 3*ga^2*u1^2*v2^2 + 4*ga^2*u1*u2^2*v1 - 8*ga^2*u1*u2*v1*v2 + 6*ga^2*u1*v1^3 + 6*ga^2*u1*v1*v2^2 - ga^2*u2^4 + 4*ga^2*u2^3*v2 - 3*ga^2*u2^2*v1^2 - 7*ga^2*u2^2*v2^2 + 6*ga^2*u2*v1^2*v2 + 6*ga^2*u2*v2^3 - 2*ga^2*v1^4 - 4*ga^2*v1^2*v2^2 - 2*ga^2*v2^4 + u1^4*v1^2 + 9*u1^4*v2^2 - 16*u1^3*u2*v1*v2 - 2*u1^3*v1^3 - 10*u1^3*v1*v2^2 + 10*u1^2*u2^2*v1^2 + 10*u1^2*u2^2*v2^2 + 14*u1^2*u2*v1^2*v2 - 10*u1^2*u2*v2^3 + u1^2*v1^4 + 2*u1^2*v1^2*v2^2 + u1^2*v2^4 - 16*u1*u2^3*v1*v2 - 10*u1*u2^2*v1^3 + 14*u1*u2^2*v1*v2^2 + 9*u2^4*v1^2 + u2^4*v2^2 - 10*u2^3*v1^2*v2 - 2*u2^3*v2^3 + u2^2*v1^4 + 2*u2^2*v1^2*v2^2 + u2^2*v2^4) * h2 +
    (-2*al*be*u1^2*v1^2 + 6*al*be*u1^2*v2^2 - 16*al*be*u1*u2*v1*v2 + 4*al*be*u1*v1^3 + 4*al*be*u1*v1*v2^2 + 6*al*be*u2^2*v1^2 - 2*al*be*u2^2*v2^2 + 4*al*be*u2*v1^2*v2 + 4*al*be*u2*v2^3 - 2*al*be*v1^4 - 4*al*be*v1^2*v2^2 - 2*al*be*v2^4 - 2*al*ga*u1^2*v1^2 - 2*al*ga*u1^2*v2^2 + 4*al*ga*u1*v1^3 + 4*al*ga*u1*v1*v2^2 - 2*al*ga*u2^2*v1^2 - 2*al*ga*u2^2*v2^2 + 4*al*ga*u2*v1^2*v2 + 4*al*ga*u2*v2^3 - 2*al*ga*v1^4 - 4*al*ga*v1^2*v2^2 - 2*al*ga*v2^4 - 2*be*ga*u1^2*v1^2 - 2*be*ga*u1^2*v2^2 + 4*be*ga*u1*v1^3 + 4*be*ga*u1*v1*v2^2 - 2*be*ga*u2^2*v1^2 - 2*be*ga*u2^2*v2^2 + 4*be*ga*u2*v1^2*v2 + 4*be*ga*u2*v2^3 - 2*be*ga*v1^4 - 4*be*ga*v1^2*v2^2 - 2*be*ga*v2^4 - ga^2*u1^2*v1^2 - ga^2*u1^2*v2^2 + 2*ga^2*u1*v1^3 + 2*ga^2*u1*v1*v2^2 - ga^2*u2^2*v1^2 - ga^2*u2^2*v2^2 + 2*ga^2*u2*v1^2*v2 + 2*ga^2*u2*v2^3 - ga^2*v1^4 - 2*ga^2*v1^2*v2^2 - ga^2*v2^4 - u1^4*v1^2 - u1^4*v2^2 + 4*u1^3*v1^3 - 4*u1^3*v1*v2^2 - 2*u1^2*u2^2*v1^2 - 2*u1^2*u2^2*v2^2 + 20*u1^2*u2*v1^2*v2 - 4*u1^2*u2*v2^3 - 7*u1^2*v1^4 - 2*u1^2*v1^2*v2^2 + 5*u1^2*v2^4 - 4*u1*u2^2*v1^3 + 20*u1*u2^2*v1*v2^2 - 24*u1*u2*v1^3*v2 - 24*u1*u2*v1*v2^3 + 6*u1*v1^5 + 12*u1*v1^3*v2^2 + 6*u1*v1*v2^4 - u2^4*v1^2 - u2^4*v2^2 - 4*u2^3*v1^2*v2 + 4*u2^3*v2^3 + 5*u2^2*v1^4 - 2*u2^2*v1^2*v2^2 - 7*u2^2*v2^4 + 6*u2*v1^4*v2 + 12*u2*v1^2*v2^3 + 6*u2*v2^5 - 2*v1^6 - 6*v1^4*v2^2 - 6*v1^2*v2^4 - 2*v2^6) * h3


/-- The rescaled nine-point centre, from `B - A = u`, `C - A = v`: `4D (N - A)`. -/
def N4x (u1 u2 v1 v2 : ℝ) : ℝ :=
  2 * (u1 * v2 - u2 * v1) * (u1 + v1) - ((u1 ^ 2 + u2 ^ 2) * v2 - (v1 ^ 2 + v2 ^ 2) * u2)

def N4y (u1 u2 v1 v2 : ℝ) : ℝ :=
  2 * (u1 * v2 - u2 * v1) * (u2 + v2) - ((v1 ^ 2 + v2 ^ 2) * u1 - (u1 ^ 2 + u2 ^ 2) * v1)

lemma cross_eq (A B C : ℝ × ℝ) :
    cross A B C = (B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1) := by
  simp only [cross]; ring

lemma npc_coords (A B C N : ℝ × ℝ) (ρ : ℝ) (hN : IsNinePointCircle A B C N ρ) :
    4 * cross A B C * (N.1 - A.1) = N4x (B.1 - A.1) (B.2 - A.2) (C.1 - A.1) (C.2 - A.2) ∧
    4 * cross A B C * (N.2 - A.2) = N4y (B.1 - A.1) (B.2 - A.2) (C.1 - A.1) (C.2 - A.2) := by
  obtain ⟨-, m1, m2, m3⟩ := hN
  simp only [OnCircle, sqDist, mid] at m1 m2 m3
  simp only [N4x, N4y, cross]
  constructor
  · linear_combination 4 * (A.2 - C.2) * (m1 - m2) - 4 * (A.2 - B.2) * (m1 - m3)
  · linear_combination -4 * (A.1 - C.1) * (m1 - m2) + 4 * (A.1 - B.1) * (m1 - m3)

lemma rho_mul (A B C N : ℝ × ℝ) (ρ la lb lc : ℝ) (hD : cross A B C ≠ 0)
    (hN : IsNinePointCircle A B C N ρ) (hla : 0 < la) (hlb : 0 < lb) (hlc : 0 < lc)
    (ha2 : la ^ 2 = sqDist B C) (hb2 : lb ^ 2 = sqDist C A) (hc2 : lc ^ 2 = sqDist A B) :
    ρ * (4 * |cross A B C|) = la * lb * lc := by
  obtain ⟨hn1, hn2⟩ := npc_coords A B C N ρ hN
  obtain ⟨hρ, -, -, m3⟩ := hN
  simp only [OnCircle, sqDist, mid] at m3 ha2 hb2 hc2
  have h16 : (ρ * (4 * |cross A B C|)) ^ 2 = (la * lb * lc) ^ 2 := by
    have e : (ρ * (4 * |cross A B C|)) ^ 2 =
        (2 * cross A B C * (B.1 - A.1) - 4 * cross A B C * (N.1 - A.1)) ^ 2 +
        (2 * cross A B C * (B.2 - A.2) - 4 * cross A B C * (N.2 - A.2)) ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs, ← m3]; ring
    rw [e, hn1, hn2, mul_pow, mul_pow, ha2, hb2, hc2]
    simp only [N4x, N4y, cross]; ring
  exact (sq_eq_sq₀ (by positivity) (by positivity)).mp h16


/-- **Distance formula.** `|N P|² = (ρ - σ r)²` for the circle `(P, r)` touching the three side
lines with sign pattern `(ea, eb, ec)`, `σ = ea·eb·ec`. -/
lemma dist_formula (A B C N P : ℝ × ℝ) (ρ r la lb lc ea eb ec : ℝ) (hD : cross A B C ≠ 0)
    (hN : IsNinePointCircle A B C N ρ) (hla : 0 < la) (hlb : 0 < lb) (hlc : 0 < lc)
    (ha2 : la ^ 2 = sqDist B C) (hb2 : lb ^ 2 = sqDist C A) (hc2 : lc ^ 2 = sqDist A B)
    (hea : ea ^ 2 = 1) (heb : eb ^ 2 = 1) (hec : ec ^ 2 = 1)
    (hS : 0 < ea * la + eb * lb + ec * lc) (hP : GPred A B C P r ea eb ec) :
    sqDist N P = (ρ - ea * eb * ec * r) ^ 2 := by
  have hρ := rho_mul A B C N ρ la lb lc hD hN hla hlb hlc ha2 hb2 hc2
  obtain ⟨hn1, hn2⟩ := npc_coords A B C N ρ hN
  obtain ⟨hr, hP1, hP2⟩ :=
    (core A B C P r la lb lc ea eb ec hD hla hlb hlc ha2 hb2 hc2 hea heb hec hS).mp hP
  have hS0 : ea * la + eb * lb + ec * lc ≠ 0 := hS.ne'
  have hrS : r * (ea * la + eb * lb + ec * lc) = |cross A B C| := by rw [hr]; field_simp
  have hP1' : (ea * la + eb * lb + ec * lc) * (P.1 - A.1) =
      eb * lb * (B.1 - A.1) + ec * lc * (C.1 - A.1) := by
    rw [hP1]; field_simp; ring
  have hP2' : (ea * la + eb * lb + ec * lc) * (P.2 - A.2) =
      eb * lb * (B.2 - A.2) + ec * lc * (C.2 - A.2) := by
    rw [hP2]; field_simp; ring
  have ha2' := ha2; have hb2' := hb2; have hc2' := hc2
  simp only [sqDist] at ha2' hb2' hc2'
  have k := key (B.1 - A.1) (B.2 - A.2) (C.1 - A.1) (C.2 - A.2) (ea * la) (eb * lb) (ec * lc)
    (by rw [mul_pow, hea, one_mul, ha2']; ring) (by rw [mul_pow, heb, one_mul, hb2'])
    (by rw [mul_pow, hec, one_mul, hc2']; ring)
  have hσ : (ea * la * (eb * lb) * (ec * lc)) ^ 2 = (la * lb * lc) ^ 2 := by
    have : (ea * la * (eb * lb) * (ec * lc)) ^ 2 =
        ea ^ 2 * eb ^ 2 * ec ^ 2 * (la * lb * lc) ^ 2 := by ring
    rw [this, hea, heb, hec]; ring
  rw [cross_eq] at hρ hrS hn1 hn2 hD
  simp only [N4x, N4y] at hn1 hn2
  have hDt : ((B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1)) ^ 2 =
      |(B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1)| ^ 2 := (sq_abs _).symm
  generalize |(B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1)| = t at hρ hrS hDt
  generalize hDdef : (B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1) = D at hρ hrS hn1 hn2 hD hDt k
  generalize hSdef : ea * la + eb * lb + ec * lc = S at hS0 hrS hP1' hP2' k
  have hne : (4 * D * S) ^ 2 ≠ 0 := by positivity
  apply mul_left_cancel₀ hne
  have E1 : 4 * D * S * (N.1 - P.1) = S * (4 * D * (N.1 - A.1)) -
      4 * D * (S * (P.1 - A.1)) := by ring
  have E2 : 4 * D * S * (N.2 - P.2) = S * (4 * D * (N.2 - A.2)) -
      4 * D * (S * (P.2 - A.2)) := by ring
  have L : (4 * D * S) ^ 2 * sqDist N P = (4 * D * S * (N.1 - P.1)) ^ 2 +
      (4 * D * S * (N.2 - P.2)) ^ 2 := by simp only [sqDist]; ring
  rw [L, E1, E2, hn1, hn2, hP1', hP2']
  have hsg : (ea * eb * ec) ^ 2 = 1 := by
    have : (ea * eb * ec) ^ 2 = ea ^ 2 * eb ^ 2 * ec ^ 2 := by ring
    rw [this, hea, heb, hec]; ring
  linear_combination k + S ^ 2 * hσ - (S * (-8 * D ^ 2 * (ea * eb * ec) + (la * lb * lc) * S + 4 * S * ρ * t)) * hρ + (-16 * (-D ^ 2 + S ^ 2 * r ^ 2 * (ea * eb * ec) ^ 2 - 2 * S ^ 2 * r * ρ * (ea * eb * ec) + S ^ 2 * ρ ^ 2 + 2 * S * ρ * (ea * eb * ec) * t - t ^ 2)) * hDt + (-16 * (ea * eb * ec) * t ^ 2 * (S * r * (ea * eb * ec) - 2 * S * ρ + (ea * eb * ec) * t)) * hrS -
    16 * t ^ 4 * hsg


/-- Two circles whose centres are at distance `|k|`, `k ≠ 0`, with `r₂² = (r₁ - k)²`, have exactly
one common point. (`k = r₁ + r₂`: external tangency; `k = r₁ - r₂`: internal.) -/
lemma tangent_of_dist (c₁ c₂ : ℝ × ℝ) (r₁ r₂ k : ℝ) (hk : k ≠ 0) (hd : sqDist c₁ c₂ = k ^ 2)
    (h2 : r₂ ^ 2 = (r₁ - k) ^ 2) : Tangent c₁ r₁ c₂ r₂ := by
  simp only [sqDist] at hd
  refine ⟨(c₁.1 + r₁ / k * (c₂.1 - c₁.1), c₁.2 + r₁ / k * (c₂.2 - c₁.2)), ⟨?_, ?_⟩, ?_⟩
  · simp only [OnCircle, sqDist]
    have : (c₁.1 + r₁ / k * (c₂.1 - c₁.1) - c₁.1) ^ 2 + (c₁.2 + r₁ / k * (c₂.2 - c₁.2) - c₁.2) ^ 2
        = (r₁ / k) ^ 2 * ((c₁.1 - c₂.1) ^ 2 + (c₁.2 - c₂.2) ^ 2) := by ring
    rw [this, hd]; field_simp
  · simp only [OnCircle, sqDist]
    have : (c₁.1 + r₁ / k * (c₂.1 - c₁.1) - c₂.1) ^ 2 + (c₁.2 + r₁ / k * (c₂.2 - c₁.2) - c₂.2) ^ 2
        = (r₁ / k - 1) ^ 2 * ((c₁.1 - c₂.1) ^ 2 + (c₁.2 - c₂.2) ^ 2) := by ring
    rw [this, hd, h2]; field_simp
  · rintro ⟨y1, y2⟩ ⟨hY1, hY2⟩
    simp only [OnCircle, sqDist] at hY1 hY2
    have hsum : (k * (y1 - c₁.1) - r₁ * (c₂.1 - c₁.1)) ^ 2 +
        (k * (y2 - c₁.2) - r₁ * (c₂.2 - c₁.2)) ^ 2 = 0 := by
      linear_combination (k ^ 2 - k * r₁) * hY1 + (r₁ ^ 2 - k * r₁) * hd + k * r₁ * hY2 +
        k * r₁ * h2
    have z1 : k * (y1 - c₁.1) - r₁ * (c₂.1 - c₁.1) = 0 := by
      nlinarith [sq_nonneg (k * (y1 - c₁.1) - r₁ * (c₂.1 - c₁.1)),
        sq_nonneg (k * (y2 - c₁.2) - r₁ * (c₂.2 - c₁.2))]
    have z2 : k * (y2 - c₁.2) - r₁ * (c₂.2 - c₁.2) = 0 := by
      nlinarith [sq_nonneg (k * (y1 - c₁.1) - r₁ * (c₂.1 - c₁.1)),
        sq_nonneg (k * (y2 - c₁.2) - r₁ * (c₂.2 - c₁.2))]
    ext
    · field_simp; linarith
    · field_simp; linarith

/-- Positivity of `x, y, z` from `xyz > 0` and positive pairwise sums. -/
lemma pos3 (x y z : ℝ) (hxy : 0 < x + y) (hyz : 0 < y + z) (hzx : 0 < z + x) (h : 0 < x * y * z) :
    0 < x ∧ 0 < y ∧ 0 < z := by
  refine ⟨?_, ?_, ?_⟩
  · by_contra hx; push Not at hx
    have : 0 < y * z := mul_pos (by linarith) (by linarith)
    nlinarith
  · by_contra hy; push Not at hy
    have : 0 < x * z := mul_pos (by linarith) (by linarith)
    nlinarith
  · by_contra hz; push Not at hz
    have : 0 < x * y := mul_pos (by linarith) (by linarith)
    nlinarith

/-- Side lengths of a nondegenerate coordinate triangle, and the strict triangle inequalities. -/
lemma sides (A B C : ℝ × ℝ) (hD : cross A B C ≠ 0) :
    ∃ la lb lc : ℝ, 0 < la ∧ 0 < lb ∧ 0 < lc ∧ la ^ 2 = sqDist B C ∧ lb ^ 2 = sqDist C A ∧
      lc ^ 2 = sqDist A B ∧ 0 < -la + lb + lc ∧ 0 < la - lb + lc ∧ 0 < la + lb - lc ∧
      4 * cross A B C ^ 2 =
        (la + lb + lc) * ((-la + lb + lc) * (la - lb + lc) * (la + lb - lc)) := by
  have pos : ∀ p q : ℝ × ℝ, (p.1 = q.1 → p.2 = q.2 → cross A B C = 0) → 0 < sqDist p q := by
    intro p q hpq
    simp only [sqDist]
    by_contra hle; push Not at hle
    have h1 : p.1 = q.1 := by nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]
    have h2 : p.2 = q.2 := by nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]
    exact hD (hpq h1 h2)
  have pa := pos B C (fun h1 h2 => by simp only [cross]; rw [h1, h2]; ring)
  have pb := pos C A (fun h1 h2 => by simp only [cross]; rw [h1, h2]; ring)
  have pc := pos A B (fun h1 h2 => by simp only [cross]; rw [h1, h2]; ring)
  refine ⟨√(sqDist B C), √(sqDist C A), √(sqDist A B), Real.sqrt_pos.mpr pa,
    Real.sqrt_pos.mpr pb, Real.sqrt_pos.mpr pc, Real.sq_sqrt pa.le, Real.sq_sqrt pb.le,
    Real.sq_sqrt pc.le, ?_⟩
  set la := √(sqDist B C)
  set lb := √(sqDist C A)
  set lc := √(sqDist A B)
  have ha : la ^ 2 = sqDist B C := Real.sq_sqrt pa.le
  have hb : lb ^ 2 = sqDist C A := Real.sq_sqrt pb.le
  have hc : lc ^ 2 = sqDist A B := Real.sq_sqrt pc.le
  have heron : 4 * cross A B C ^ 2 =
      (la + lb + lc) * ((-la + lb + lc) * (la - lb + lc) * (la + lb - lc)) := by
    have e : (la + lb + lc) * ((-la + lb + lc) * (la - lb + lc) * (la + lb - lc)) =
        2 * la ^ 2 * lb ^ 2 + 2 * lb ^ 2 * lc ^ 2 + 2 * lc ^ 2 * la ^ 2 - (la ^ 2) ^ 2 -
          (lb ^ 2) ^ 2 - (lc ^ 2) ^ 2 := by ring
    rw [e, ha, hb, hc]; simp only [sqDist, cross]; ring
  have hla := Real.sqrt_pos.mpr pa
  have hlb := Real.sqrt_pos.mpr pb
  have hlc := Real.sqrt_pos.mpr pc
  have hprod : 0 < (-la + lb + lc) * (la - lb + lc) * (la + lb - lc) := by
    have h4 : 0 < 4 * cross A B C ^ 2 := by positivity
    rw [heron] at h4
    exact pos_of_mul_pos_right h4 (by positivity)
  obtain ⟨x, y, z⟩ := pos3 _ _ _ (by linarith) (by linarith) (by linarith) hprod
  exact ⟨x, y, z, heron⟩


/-- Part 1: the nine-point circle is tangent to the excircle opposite `A`. -/
lemma exc_tangent (A B C N P : ℝ × ℝ) (ρ r : ℝ) (hD : cross A B C ≠ 0)
    (hN : IsNinePointCircle A B C N ρ) (hP : IsExcircle A B C P r) : Tangent N ρ P r := by
  obtain ⟨la, lb, lc, hla, hlb, hlc, ha2, hb2, hc2, hx, -, -, -⟩ := sides A B C hD
  have hP' := (isExcircle_iff_gpred A B C P r).mp hP
  have hd := dist_formula A B C N P ρ r la lb lc (-1) 1 1 hD hN hla hlb hlc ha2 hb2 hc2
    (by norm_num) (by norm_num) (by norm_num) (by linarith) hP'
  have hρ := hN.1
  have hr := hP.1
  exact tangent_of_dist N P ρ r (ρ + r) (by positivity) (by rw [hd]; ring) (by ring)

/-- If the nine-point radius equals the inradius, the triangle is equilateral. -/
lemma equilateral_of_eq (A B C N I : ℝ × ℝ) (ρ r : ℝ) (hD : cross A B C ≠ 0)
    (hN : IsNinePointCircle A B C N ρ) (hI : IsIncircle A B C I r) (h : ρ = r) :
    Equilateral A B C := by
  obtain ⟨la, lb, lc, hla, hlb, hlc, ha2, hb2, hc2, hx, hy, hz, heron⟩ := sides A B C hD
  have hI' := (isIncircle_iff_gpred A B C I r).mp hI
  have hρ := rho_mul A B C N ρ la lb lc hD hN hla hlb hlc ha2 hb2 hc2
  obtain ⟨hr, -, -⟩ := (core A B C I r la lb lc 1 1 1 hD hla hlb hlc ha2 hb2 hc2
    (by norm_num) (by norm_num) (by norm_num) (by linarith)).mp hI'
  have hS : (0 : ℝ) < 1 * la + 1 * lb + 1 * lc := by linarith
  have hrS : r * (1 * la + 1 * lb + 1 * lc) = |cross A B C| := by rw [hr]; field_simp
  subst h
  -- 4 D² = S · (abc) and Heron 4 D² = S · xyz, so abc = xyz
  have h1 : 4 * cross A B C ^ 2 = (la + lb + lc) * (la * lb * lc) := by
    have hsq : cross A B C ^ 2 = |cross A B C| ^ 2 := (sq_abs _).symm
    linear_combination 4 * hsq - 4 * |cross A B C| * hrS + (la + lb + lc) * hρ
  have h2 : la * lb * lc = (-la + lb + lc) * (la - lb + lc) * (la + lb - lc) := by
    have hS' : (0 : ℝ) < la + lb + lc := by linarith
    have := h1.symm.trans heron
    exact mul_left_cancel₀ hS'.ne' this
  set x := -la + lb + lc; set y := la - lb + lc; set z := la + lb - lc
  have hsum : x * (y - z) ^ 2 + y * (z - x) ^ 2 + z * (x - y) ^ 2 = 0 := by
    have : 8 * (la * lb * lc) = (x + y) * (y + z) * (z + x) := by simp only [x, y, z]; ring
    nlinarith [this, h2]
  have t1 : x * (y - z) ^ 2 = 0 := by
    nlinarith [mul_nonneg hx.le (sq_nonneg (y - z)), mul_nonneg hy.le (sq_nonneg (z - x)),
      mul_nonneg hz.le (sq_nonneg (x - y))]
  have t2 : y * (z - x) ^ 2 = 0 := by
    nlinarith [mul_nonneg hx.le (sq_nonneg (y - z)), mul_nonneg hy.le (sq_nonneg (z - x)),
      mul_nonneg hz.le (sq_nonneg (x - y))]
  have e1 : y = z := by
    have := (mul_eq_zero.mp t1).resolve_left hx.ne'
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this; linarith
  have e2 : z = x := by
    have := (mul_eq_zero.mp t2).resolve_left hy.ne'
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this; linarith
  have hab : la = lb := by simp only [x, y, z] at e1 e2; linarith
  have hbc : lb = lc := by simp only [x, y, z] at e1 e2; linarith
  refine ⟨?_, ?_⟩
  · rw [← hc2, ← ha2, hab, hbc]
  · rw [← ha2, ← hb2, hab]

/-- Part 2: the nine-point circle and the incircle are internally tangent. -/
lemma inc_tangent (A B C N I : ℝ × ℝ) (ρ r : ℝ) (hD : cross A B C ≠ 0)
    (hN : IsNinePointCircle A B C N ρ) (hne : ¬ Equilateral A B C) (hI : IsIncircle A B C I r) :
    InternallyTangent N ρ I r := by
  obtain ⟨la, lb, lc, hla, hlb, hlc, ha2, hb2, hc2, -, -, -, -⟩ := sides A B C hD
  have hI' := (isIncircle_iff_gpred A B C I r).mp hI
  have hd := dist_formula A B C N I ρ r la lb lc 1 1 1 hD hN hla hlb hlc ha2 hb2 hc2
    (by norm_num) (by norm_num) (by norm_num) (by linarith) hI'
  have hd' : sqDist N I = (ρ - r) ^ 2 := by rw [hd]; ring
  have hk : ρ - r ≠ 0 := fun h0 =>
    hne (equilateral_of_eq A B C N I ρ r hD hN hI (by linarith))
  exact ⟨tangent_of_dist N I ρ r (ρ - r) hk hd' (by ring), hd'⟩

/-- Statement B holds. -/
theorem statementB : B.Statement := by
  intro A B C hD N ρ hN
  have hD1 : cross B C A ≠ 0 := by
    have : cross B C A = cross A B C := by simp only [cross]; ring
    rw [this]; exact hD
  have hD2 : cross C A B ≠ 0 := by
    have : cross C A B = cross A B C := by simp only [cross]; ring
    rw [this]; exact hD
  obtain ⟨hρ, m1, m2, m3⟩ := hN
  refine ⟨fun P r hP => exc_tangent A B C N P ρ r hD ⟨hρ, m1, m2, m3⟩ hP,
    fun P r hP => exc_tangent B C A N P ρ r hD1 ⟨hρ, m2, m3, m1⟩ hP,
    fun P r hP => exc_tangent C A B N P ρ r hD2 ⟨hρ, m3, m1, m2⟩ hP,
    fun hne I r hI => inc_tangent A B C N I ρ r hD ⟨hρ, m1, m2, m3⟩ hne hI⟩

end TuriMath.Feuerbach.ProofAux

namespace TuriMath.Feuerbach

/-- **Feuerbach's theorem** (statement A). -/
theorem main : A.Statement := equiv.mpr ProofAux.statementB

end TuriMath.Feuerbach
