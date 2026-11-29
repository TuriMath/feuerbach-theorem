import Mathlib
import Theorems.Feuerbach.A
import Theorems.Feuerbach.B

/-!
# Feuerbach: statements A and B are equivalent (Euler)

Plan: both statements describe the same circles.  We prove that B's coordinate predicates
`IsNinePointCircle`, `IsIncircle`, `IsExcircle` pin down exactly Mathlib's `ninePointCircle`,
`insphere`, `exsphere {i}` (in `EuclideanSpace ℝ (Fin 2)`, via barycentric weights proportional to
`±` side lengths), transport along an isometry for an arbitrary plane, and then match the two
statements conjunct by conjunct.
-/

namespace TuriMath.Feuerbach.Equiv

open TuriMath.Feuerbach.B

/-! ## Part 1: pure algebra of the signed barycentric weights -/

lemma touch_sign (X D e l r : ℝ) (hD : D ≠ 0) (he : e ^ 2 = 1) (hl : 0 < l) (hr : 0 < r)
    (hX : X ^ 2 = r ^ 2 * l ^ 2) (hs : 0 < e * (D * X)) : X * |D| = e * l * r * D := by
  have hX' : X = r * l ∨ X = -(r * l) := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp; rw [hX]; ring
  have he' : e = 1 ∨ e = -1 := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp; rw [he]; ring
  have hrl : 0 < r * l := mul_pos hr hl
  rcases lt_or_gt_of_ne hD with hD | hD <;> rcases he' with rfl | rfl <;> rcases hX' with rfl | rfl <;>
    first
    | (rw [abs_of_neg hD]; nlinarith)
    | (rw [abs_of_pos hD]; nlinarith)

/-- The generic "touches the three side lines, with prescribed sign pattern" predicate. -/
def GPred (a b c P : ℝ × ℝ) (r ea eb ec : ℝ) : Prop :=
  0 < r ∧ TouchesLine P r b c ∧ TouchesLine P r c a ∧ TouchesLine P r a b ∧
    0 < ea * (cross a b c * cross P b c) ∧ 0 < eb * (cross a b c * cross a P c) ∧
    0 < ec * (cross a b c * cross a b P)

lemma core (a b c P : ℝ × ℝ) (r la lb lc ea eb ec : ℝ) (hD : cross a b c ≠ 0)
    (hla : 0 < la) (hlb : 0 < lb) (hlc : 0 < lc)
    (ha2 : la ^ 2 = sqDist b c) (hb2 : lb ^ 2 = sqDist c a) (hc2 : lc ^ 2 = sqDist a b)
    (hea : ea ^ 2 = 1) (heb : eb ^ 2 = 1) (hec : ec ^ 2 = 1)
    (hS : 0 < ea * la + eb * lb + ec * lc) :
    GPred a b c P r ea eb ec ↔
      (r = |cross a b c| / (ea * la + eb * lb + ec * lc) ∧
       P.1 = (ea * la * a.1 + eb * lb * b.1 + ec * lc * c.1) / (ea * la + eb * lb + ec * lc) ∧
       P.2 = (ea * la * a.2 + eb * lb * b.2 + ec * lc * c.2) / (ea * la + eb * lb + ec * lc)) := by
  set D := cross a b c with hDdef
  set S := ea * la + eb * lb + ec * lc with hSdef
  have hS0 : S ≠ 0 := hS.ne'
  have hDabs : 0 < |D| := abs_pos.mpr hD
  have e1 : cross P b c + cross a P c + cross a b P = D := by
    simp only [hDdef, cross]; ring
  have e2 : cross b c P = cross P b c := by simp only [cross]; ring
  have e3 : cross c a P = cross a P c := by simp only [cross]; ring
  have e4 : D * P.1 = cross P b c * a.1 + cross a P c * b.1 + cross a b P * c.1 := by
    simp only [hDdef, cross]; ring
  have e5 : D * P.2 = cross P b c * a.2 + cross a P c * b.2 + cross a b P * c.2 := by
    simp only [hDdef, cross]; ring
  constructor
  · rintro ⟨hr, t1, t2, t3, s1, s2, s3⟩
    simp only [TouchesLine, e2, e3, ← ha2, ← hb2, ← hc2] at t1 t2 t3
    have x1 := touch_sign _ D ea la r hD hea hla hr t1 s1
    have x2 := touch_sign _ D eb lb r hD heb hlb hr t2 s2
    have x3 := touch_sign _ D ec lc r hD hec hlc hr t3 s3
    have hrS : r * S = |D| := by
      have : D * (r * S) = D * |D| := by
        have := congrArg (· * |D|) e1
        simp only [add_mul] at this
        rw [x1, x2, x3] at this
        simp only [hSdef]; nlinarith [this]
      exact mul_left_cancel₀ hD this
    have hr' : r = |D| / S := by rw [← hrS]; field_simp
    have k1 : |D| * P.1 = r * (ea * la * a.1 + eb * lb * b.1 + ec * lc * c.1) := by
      apply mul_left_cancel₀ hD
      linear_combination |D| * e4 + a.1 * x1 + b.1 * x2 + c.1 * x3
    have k2 : |D| * P.2 = r * (ea * la * a.2 + eb * lb * b.2 + ec * lc * c.2) := by
      apply mul_left_cancel₀ hD
      linear_combination |D| * e5 + a.2 * x1 + b.2 * x2 + c.2 * x3
    refine ⟨hr', ?_, ?_⟩
    · apply mul_left_cancel₀ hDabs.ne'
      rw [k1, hr']; field_simp
    · apply mul_left_cancel₀ hDabs.ne'
      rw [k2, hr']; field_simp
  · rintro ⟨hr, h1, h2⟩
    have hr0 : 0 < r := by rw [hr]; positivity
    obtain ⟨wa, hwa⟩ : ∃ w : ℝ, w = ea * la / S := ⟨_, rfl⟩
    obtain ⟨wb, hwb⟩ : ∃ w : ℝ, w = eb * lb / S := ⟨_, rfl⟩
    obtain ⟨wc, hwc⟩ : ∃ w : ℝ, w = ec * lc / S := ⟨_, rfl⟩
    have hw : wa + wb + wc = 1 := by
      rw [hwa, hwb, hwc, ← add_div, ← add_div, div_eq_one_iff_eq hS0]
    have hP1 : P.1 = wa * a.1 + wb * b.1 + wc * c.1 := by rw [h1, hwa, hwb, hwc]; ring
    have hP2 : P.2 = wa * a.2 + wb * b.2 + wc * c.2 := by rw [h2, hwa, hwb, hwc]; ring
    have hX : cross P b c = wa * D := by
      simp only [cross, hDdef]; rw [hP1, hP2]
      linear_combination (c.1 * b.2 - b.1 * c.2) * hw
    have hY : cross a P c = wb * D := by
      simp only [cross, hDdef]; rw [hP1, hP2]
      linear_combination (a.1 * c.2 - c.1 * a.2) * hw
    have hZ : cross a b P = wc * D := by
      simp only [cross, hDdef]; rw [hP1, hP2]
      linear_combination (b.1 * a.2 - a.1 * b.2) * hw
    have hDsq : |D| ^ 2 = D ^ 2 := sq_abs D
    have sq1 : ∀ (e l : ℝ) (w : ℝ), e ^ 2 = 1 → w = e * l / S →
        (w * D) ^ 2 = r ^ 2 * l ^ 2 := by
      intro e l w he hw'
      rw [hr, hw']
      have h3 : (e * l / S * D) ^ 2 = e ^ 2 * l ^ 2 * D ^ 2 / S ^ 2 := by ring
      have h4 : (|D| / S) ^ 2 * l ^ 2 = l ^ 2 * |D| ^ 2 / S ^ 2 := by ring
      rw [h3, h4, he, hDsq]; ring
    have sg : ∀ (e l w : ℝ), e ^ 2 = 1 → 0 < l → w = e * l / S → 0 < e * (D * (w * D)) := by
      intro e l w he hl hw'
      have : e * (D * (w * D)) = e ^ 2 * l * D ^ 2 / S := by rw [hw']; ring
      rw [this, he]; positivity
    refine ⟨hr0, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show cross b c P ^ 2 = r ^ 2 * sqDist b c
      rw [e2, hX, ← ha2]; exact sq1 _ _ _ hea hwa
    · show cross c a P ^ 2 = r ^ 2 * sqDist c a
      rw [e3, hY, ← hb2]; exact sq1 _ _ _ heb hwb
    · show cross a b P ^ 2 = r ^ 2 * sqDist a b
      rw [hZ, ← hc2]; exact sq1 _ _ _ hec hwc
    · rw [hX]; exact sg _ _ _ hea hla hwa
    · rw [hY]; exact sg _ _ _ heb hlb hwb
    · rw [hZ]; exact sg _ _ _ hec hlc hwc


/-! ## Part 2: the plane `E` and heights -/

abbrev E := EuclideanSpace ℝ (Fin 2)

/-- Coordinates of a point of the plane. -/
def toRR (p : E) : ℝ × ℝ := (p 0, p 1)

/-- The point of the plane with the given coordinates. -/
def ofRR (q : ℝ × ℝ) : E := !₂[q.1, q.2]

@[simp] lemma toRR_ofRR (q : ℝ × ℝ) : toRR (ofRR q) = q := by simp [toRR, ofRR]

@[simp] lemma ofRR_toRR (p : E) : ofRR (toRR p) = p := by
  ext i; fin_cases i <;> simp [toRR, ofRR]

lemma dist_sq_toRR (p q : E) : dist p q ^ 2 = sqDist (toRR p) (toRR q) := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two, sqDist, toRR, Real.dist_eq, sq_abs]

lemma height_sq (T : Affine.Triangle ℝ E) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) :
    T.height i ^ 2 * dist (T.points j) (T.points k) ^ 2 =
      (cross (toRR (T.points i)) (toRR (T.points j)) (toRR (T.points k))) ^ 2 := by
  have hc : ∀ m : Fin 3, m ≠ i ↔ m = j ∨ m = k := by
    revert i j k; decide
  have hF := T.altitudeFoot_mem_affineSpan_image_compl i
  have himg : T.points '' ({i}ᶜ : Set (Fin 3)) = {T.points j, T.points k} := by
    ext x
    simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_insert_iff]
    constructor
    · rintro ⟨m, hm, rfl⟩
      rcases (hc m).mp hm with rfl | rfl <;> simp
    · rintro (rfl | rfl)
      · exact ⟨j, hij.symm, rfl⟩
      · exact ⟨k, hik.symm, rfl⟩
  rw [himg] at hF
  obtain ⟨r, hr⟩ := (mem_affineSpan_pair_iff_exists_lineMap_eq).mp hF
  have p1 := T.inner_vsub_altitudeFoot_vsub_altitudeFoot_eq_zero hij
  have p2 := T.inner_vsub_altitudeFoot_vsub_altitudeFoot_eq_zero hik
  have hF0 : (T.altitudeFoot i) 0 = r * (T.points k 0 - T.points j 0) + T.points j 0 := by
    rw [← hr]; simp [AffineMap.lineMap_apply]
  have hF1 : (T.altitudeFoot i) 1 = r * (T.points k 1 - T.points j 1) + T.points j 1 := by
    rw [← hr]; simp [AffineMap.lineMap_apply]
  have hh := dist_sq_toRR (T.points i) (T.altitudeFoot i)
  have hw := dist_sq_toRR (T.points j) (T.points k)
  simp only [Affine.Simplex.height, sqDist, toRR] at hh hw ⊢
  simp only [cross, toRR]
  simp [PiLp.inner_apply, Fin.sum_univ_two] at p1 p2
  rw [hh, hw]
  simp only [hF0, hF1] at p1 p2 ⊢
  generalize (T.points i).ofLp 0 = xi at *
  generalize (T.points i).ofLp 1 = yi at *
  generalize (T.points j).ofLp 0 = xj at *
  generalize (T.points j).ofLp 1 = yj at *
  generalize (T.points k).ofLp 0 = xk at *
  generalize (T.points k).ofLp 1 = yk at *
  linear_combination
    ((xi - (r * (xk - xj) + xj)) * (xk - xj) + (yi - (r * (yk - yj) + yj)) * (yk - yj)) * (p2 - p1)


/-! ## Part 3: Mathlib's spheres in coordinates -/

/-- Coordinates of vertex `m`. -/
def cc (T : Affine.Triangle ℝ E) (m : Fin 3) : ℝ × ℝ := toRR (T.points m)

/-- The length of the side opposite vertex `m`. -/
noncomputable def side (T : Affine.Triangle ℝ E) (m : Fin 3) : ℝ :=
  dist (T.points (m + 1)) (T.points (m + 2))

/-- Twice the signed area. -/
def Dt (T : Affine.Triangle ℝ E) : ℝ := cross (cc T 0) (cc T 1) (cc T 2)

lemma cross_rot (T : Affine.Triangle ℝ E) (m : Fin 3) :
    cross (cc T m) (cc T (m + 1)) (cc T (m + 2)) = Dt T := by
  fin_cases m <;> simp [Dt, cross] <;> ring

lemma ne_rot (m : Fin 3) : m ≠ m + 1 ∧ m ≠ m + 2 ∧ m + 1 ≠ m + 2 := by
  fin_cases m <;> decide

lemma side_pos (T : Affine.Triangle ℝ E) (m : Fin 3) : 0 < side T m := by
  have := (ne_rot m).2.2
  exact dist_pos.mpr (fun h => this (T.independent.injective h))

lemma height_mul (T : Affine.Triangle ℝ E) (m : Fin 3) : T.height m * side T m = |Dt T| := by
  have h := height_sq T (ne_rot m).1 (ne_rot m).2.1 (ne_rot m).2.2
  have h2 : cross (toRR (T.points m)) (toRR (T.points (m + 1))) (toRR (T.points (m + 2))) =
      Dt T := cross_rot T m
  rw [h2] at h
  have hp : 0 ≤ T.height m * side T m := (mul_pos (T.height_pos m) (side_pos T m)).le
  have : (T.height m * side T m) ^ 2 = |Dt T| ^ 2 := by rw [sq_abs, mul_pow]; exact h
  exact (sq_eq_sq₀ hp (abs_nonneg _)).mp this

lemma Dt_ne (T : Affine.Triangle ℝ E) : Dt T ≠ 0 := by
  have := height_mul T 0
  have h0 : 0 < T.height 0 * side T 0 := mul_pos (T.height_pos 0) (side_pos T 0)
  intro hD; rw [hD, abs_zero] at this; linarith

lemma sum_rot (f : Fin 3 → ℝ) (i : Fin 3) : ∑ m, f m = f i + f (i + 1) + f (i + 2) := by
  fin_cases i <;> simp [Fin.sum_univ_three] <;> ring


/-- The sign of vertex `m`: `-1` when it is in `signs`. -/
def eps (signs : Finset (Fin 3)) (m : Fin 3) : ℝ := if m ∈ signs then -1 else 1

lemma eps_sq (signs : Finset (Fin 3)) (m : Fin 3) : eps signs m ^ 2 = 1 := by
  unfold eps; split_ifs <;> norm_num

lemma unnorm_eq (T : Affine.Triangle ℝ E) (signs : Finset (Fin 3)) (m : Fin 3) :
    T.excenterWeightsUnnorm signs m = eps signs m * side T m / |Dt T| := by
  have hD : |Dt T| ≠ 0 := abs_ne_zero.mpr (Dt_ne T)
  have hs := (side_pos T m).ne'
  have : T.height m = |Dt T| / side T m := by
    rw [eq_div_iff hs]; exact height_mul T m
  rw [Affine.Simplex.excenterWeightsUnnorm, eps, this]
  split_ifs <;> field_simp

/-- Signed sum of side lengths. -/
noncomputable def Ssum (T : Affine.Triangle ℝ E) (signs : Finset (Fin 3)) : ℝ :=
  ∑ m, eps signs m * side T m

lemma sum_unnorm (T : Affine.Triangle ℝ E) (signs : Finset (Fin 3)) :
    ∑ m, T.excenterWeightsUnnorm signs m = Ssum T signs / |Dt T| := by
  simp only [unnorm_eq, Ssum, Finset.sum_div]

lemma exsphere_radius (T : Affine.Triangle ℝ E) (signs : Finset (Fin 3))
    (hS : 0 < Ssum T signs) : (T.exsphere signs).radius = |Dt T| / Ssum T signs := by
  have hD : 0 < |Dt T| := abs_pos.mpr (Dt_ne T)
  rw [Affine.Simplex.exsphere, sum_unnorm, inv_div]
  exact abs_of_pos (by positivity)

lemma exsphere_center (T : Affine.Triangle ℝ E) (signs : Finset (Fin 3))
    (hS : 0 < Ssum T signs) (k : Fin 2) :
    (T.exsphere signs).center k =
      (∑ m, eps signs m * side T m * T.points m k) / Ssum T signs := by
  have hD : 0 < |Dt T| := abs_pos.mpr (Dt_ne T)
  have hex : T.ExcenterExists signs := by
    unfold Affine.Simplex.ExcenterExists; rw [sum_unnorm]; positivity
  have h1 := hex.sum_excenterWeights_eq_one
  rw [Affine.Simplex.exsphere, Finset.affineCombination_eq_linear_combination _ _ _ h1]
  simp only [Affine.Simplex.excenterWeights, Pi.smul_apply, smul_eq_mul, sum_unnorm,
    unnorm_eq, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_div]
  have hS' : (∑ x, eps signs x * side T x / |Dt T|) = Ssum T signs / |Dt T| := by
    rw [← Finset.sum_div]; rfl
  rw [hS']
  apply Finset.sum_congr rfl
  intro c _
  field_simp


lemma fin3_rot (i : Fin 3) : i + 1 + 1 = i + 2 ∧ i + 1 + 2 = i ∧ i + 2 + 1 = i ∧ i + 2 + 2 = i + 1 := by
  fin_cases i <;> decide

lemma sphere_iff (T : Affine.Triangle ℝ E) (i : Fin 3) (signs : Finset (Fin 3))
    (hS : 0 < Ssum T signs) (P : ℝ × ℝ) (r : ℝ) :
    GPred (cc T i) (cc T (i + 1)) (cc T (i + 2)) P r (eps signs i) (eps signs (i + 1))
        (eps signs (i + 2)) ↔
      (P = toRR (T.exsphere signs).center ∧ r = (T.exsphere signs).radius) := by
  obtain ⟨f1, f2, f3, f4⟩ := fin3_rot i
  have hS' : 0 < eps signs i * side T i + eps signs (i + 1) * side T (i + 1) +
      eps signs (i + 2) * side T (i + 2) := by
    have := sum_rot (fun m => eps signs m * side T m) i
    unfold Ssum at hS; linarith
  have hSeq : eps signs i * side T i + eps signs (i + 1) * side T (i + 1) +
      eps signs (i + 2) * side T (i + 2) = Ssum T signs := by
    have := sum_rot (fun m => eps signs m * side T m) i
    unfold Ssum; linarith
  have hD : cross (cc T i) (cc T (i + 1)) (cc T (i + 2)) ≠ 0 := by
    rw [cross_rot]; exact Dt_ne T
  have ha2 : side T i ^ 2 = sqDist (cc T (i + 1)) (cc T (i + 2)) := dist_sq_toRR _ _
  have hb2 : side T (i + 1) ^ 2 = sqDist (cc T (i + 2)) (cc T i) := by
    unfold side; rw [f1, f2]; exact dist_sq_toRR _ _
  have hc2 : side T (i + 2) ^ 2 = sqDist (cc T i) (cc T (i + 1)) := by
    unfold side; rw [f3, f4]; exact dist_sq_toRR _ _
  rw [core _ _ _ P r _ _ _ _ _ _ hD (side_pos T i) (side_pos T (i + 1)) (side_pos T (i + 2))
    ha2 hb2 hc2 (eps_sq _ _) (eps_sq _ _) (eps_sq _ _) hS', hSeq, cross_rot,
    exsphere_radius T signs hS]
  have hc0 : ∀ k, (T.exsphere signs).center k =
      (eps signs i * side T i * T.points i k + eps signs (i + 1) * side T (i + 1) * T.points (i + 1) k +
       eps signs (i + 2) * side T (i + 2) * T.points (i + 2) k) / Ssum T signs := by
    intro k
    rw [exsphere_center T signs hS k]
    exact congrArg (· / Ssum T signs)
      (sum_rot (fun m => eps signs m * side T m * T.points m k) i)
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, h1⟩
    ext
    · simp only [toRR]; rw [hc0 0]; exact h2
    · simp only [toRR]; rw [hc0 1]; exact h3
  · rintro ⟨h1, h2⟩
    refine ⟨h2, ?_, ?_⟩
    · have := congrArg Prod.fst h1; simp only [toRR] at this; rw [this, hc0 0]; rfl
    · have := congrArg Prod.snd h1; simp only [toRR] at this; rw [this, hc0 1]; rfl


/-! ## Part 4: the nine-point circle -/

lemma npc_unique (a b c N N' : ℝ × ℝ) (ρ ρ' : ℝ) (hD : cross a b c ≠ 0)
    (h : IsNinePointCircle a b c N ρ) (h' : IsNinePointCircle a b c N' ρ') :
    N = N' ∧ ρ = ρ' := by
  obtain ⟨hρ, m1, m2, m3⟩ := h
  obtain ⟨hρ', m1', m2', m3'⟩ := h'
  simp only [OnCircle, sqDist, mid] at m1 m2 m3 m1' m2' m3'
  have l1 : (N.1 - N'.1) * (b.1 - a.1) + (N.2 - N'.2) * (b.2 - a.2) = 0 := by
    linear_combination -m1 + m2 + m1' - m2'
  have l2 : (N.1 - N'.1) * (c.1 - a.1) + (N.2 - N'.2) * (c.2 - a.2) = 0 := by
    linear_combination -m1 + m3 + m1' - m3'
  have hD' : cross a b c = (b.1 - a.1) * (c.2 - a.2) - (c.1 - a.1) * (b.2 - a.2) := rfl
  have e1 : (N.1 - N'.1) * cross a b c = 0 := by
    rw [hD']; linear_combination (c.2 - a.2) * l1 - (b.2 - a.2) * l2
  have e2 : (N.2 - N'.2) * cross a b c = 0 := by
    rw [hD']; linear_combination (b.1 - a.1) * l2 - (c.1 - a.1) * l1
  have n1 : N.1 = N'.1 := by
    have := (mul_eq_zero.mp e1).resolve_right hD; linarith
  have n2 : N.2 = N'.2 := by
    have := (mul_eq_zero.mp e2).resolve_right hD; linarith
  have hN : N = N' := Prod.ext n1 n2
  subst hN
  refine ⟨rfl, ?_⟩
  have : ρ ^ 2 = ρ' ^ 2 := by rw [← m1, ← m1']
  exact (sq_eq_sq₀ hρ.le hρ'.le).mp this

lemma foc_coord (T : Affine.Triangle ℝ E) (i : Fin 3) (k : Fin 2) :
    (T.faceOppositeCentroid i) k = (T.points (i + 1) k + T.points (i + 2) k) / 2 := by
  have hc : ({i}ᶜ : Finset (Fin 3)) = {i + 1, i + 2} := by fin_cases i <;> decide
  have hne : i + 1 ≠ i + 2 := (ne_rot i).2.2
  have hw : ∑ m ∈ ({i}ᶜ : Finset (Fin 3)), ((2 : ℕ) : ℝ)⁻¹ = 1 := by
    rw [hc, Finset.sum_pair hne]; norm_num
  rw [Affine.Simplex.faceOppositeCentroid_eq_affineCombination,
    Finset.affineCombination_eq_linear_combination _ _ _ hw, hc, Finset.sum_pair hne]
  simp; ring

lemma npc_mem (T : Affine.Triangle ℝ E) (i : Fin 3) :
    OnCircle (mid (cc T (i + 1)) (cc T (i + 2))) (toRR T.ninePointCircle.center)
      T.ninePointCircle.radius := by
  have h := T.faceOppositeCentroid_mem_ninePointCircle i
  rw [EuclideanGeometry.mem_sphere] at h
  have h2 := dist_sq_toRR (T.faceOppositeCentroid i) T.ninePointCircle.center
  rw [h] at h2
  have h3 : toRR (T.faceOppositeCentroid i) = mid (cc T (i + 1)) (cc T (i + 2)) := by
    ext
    · simp only [toRR, mid, cc]; rw [foc_coord]
    · simp only [toRR, mid, cc]; rw [foc_coord]
  rw [h3] at h2
  exact h2.symm

lemma npc_isNPC (T : Affine.Triangle ℝ E) :
    IsNinePointCircle (cc T 0) (cc T 1) (cc T 2) (toRR T.ninePointCircle.center)
      T.ninePointCircle.radius := by
  refine ⟨?_, npc_mem T 0, npc_mem T 1, npc_mem T 2⟩
  rw [Affine.Simplex.ninePointCircle_radius]
  have := T.circumradius_pos
  positivity

lemma npc_iff (T : Affine.Triangle ℝ E) (N : ℝ × ℝ) (ρ : ℝ) :
    IsNinePointCircle (cc T 0) (cc T 1) (cc T 2) N ρ ↔
      (N = toRR T.ninePointCircle.center ∧ ρ = T.ninePointCircle.radius) := by
  constructor
  · intro h
    exact npc_unique _ _ _ _ _ _ _ (Dt_ne T) h (npc_isNPC T)
  · rintro ⟨rfl, rfl⟩
    exact npc_isNPC T


/-! ## Part 5: incircle, excircles, equilateral, tangency -/

lemma Ssum_empty_pos (T : Affine.Triangle ℝ E) : 0 < Ssum T ∅ := by
  have := side_pos T 0; have := side_pos T 1; have := side_pos T 2
  simp [Ssum, eps, Fin.sum_univ_three]; positivity

lemma Ssum_single_pos (T : Affine.Triangle ℝ E) (i : Fin 3) : 0 < Ssum T {i} := by
  have h := T.sum_excenterWeightsUnnorm_singleton_pos i
  rw [sum_unnorm] at h
  have hD : 0 < |Dt T| := abs_pos.mpr (Dt_ne T)
  exact (div_pos_iff_of_pos_right hD).mp h

lemma isIncircle_iff_gpred (a b c I : ℝ × ℝ) (r : ℝ) :
    IsIncircle a b c I r ↔ GPred a b c I r 1 1 1 := by
  simp [IsIncircle, GPred]

lemma isExcircle_iff_gpred (a b c P : ℝ × ℝ) (r : ℝ) :
    IsExcircle a b c P r ↔ GPred a b c P r (-1) 1 1 := by
  simp only [IsExcircle, GPred, neg_one_mul, one_mul, neg_pos]

lemma incircle_iff (T : Affine.Triangle ℝ E) (I : ℝ × ℝ) (r : ℝ) :
    IsIncircle (cc T 0) (cc T 1) (cc T 2) I r ↔
      (I = toRR T.insphere.center ∧ r = T.insphere.radius) := by
  rw [isIncircle_iff_gpred]
  have h := sphere_iff T 0 ∅ (Ssum_empty_pos T) I r
  simp only [eps, Finset.notMem_empty, if_false] at h
  exact h

lemma excircle_iff (T : Affine.Triangle ℝ E) (i : Fin 3) (P : ℝ × ℝ) (r : ℝ) :
    IsExcircle (cc T i) (cc T (i + 1)) (cc T (i + 2)) P r ↔
      (P = toRR (T.exsphere {i}).center ∧ r = (T.exsphere {i}).radius) := by
  rw [isExcircle_iff_gpred]
  have h := sphere_iff T i {i} (Ssum_single_pos T i) P r
  have e0 : eps {i} i = -1 := by simp [eps]
  have e1 : eps {i} (i + 1) = 1 := by simp [eps, (ne_rot i).1.symm]
  have e2 : eps {i} (i + 2) = 1 := by simp [eps, (ne_rot i).2.1.symm]
  rw [e0, e1, e2] at h
  exact h

lemma equilateral_iff (T : Affine.Triangle ℝ E) :
    T.Equilateral ↔ Equilateral (cc T 0) (cc T 1) (cc T 2) := by
  have s01 := dist_sq_toRR (T.points 0) (T.points 1)
  have s12 := dist_sq_toRR (T.points 1) (T.points 2)
  have s20 := dist_sq_toRR (T.points 2) (T.points 0)
  have n01 := dist_nonneg (x := T.points 0) (y := T.points 1)
  have n12 := dist_nonneg (x := T.points 1) (y := T.points 2)
  have n20 := dist_nonneg (x := T.points 2) (y := T.points 0)
  constructor
  · rintro ⟨r, hr⟩
    have a := hr 0 1 (by decide)
    have b := hr 1 2 (by decide)
    have c := hr 2 0 (by decide)
    refine ⟨?_, ?_⟩
    · show sqDist (toRR (T.points 0)) (toRR (T.points 1)) = sqDist (toRR (T.points 1)) (toRR (T.points 2))
      rw [← s01, ← s12, a, b]
    · show sqDist (toRR (T.points 1)) (toRR (T.points 2)) = sqDist (toRR (T.points 2)) (toRR (T.points 0))
      rw [← s12, ← s20, b, c]
  · rintro ⟨h1, h2⟩
    change sqDist (toRR (T.points 0)) (toRR (T.points 1)) = sqDist (toRR (T.points 1)) (toRR (T.points 2)) at h1
    change sqDist (toRR (T.points 1)) (toRR (T.points 2)) = sqDist (toRR (T.points 2)) (toRR (T.points 0)) at h2
    rw [← s01, ← s12] at h1
    rw [← s12, ← s20] at h2
    have q1 : dist (T.points 0) (T.points 1) = dist (T.points 1) (T.points 2) :=
      (sq_eq_sq₀ n01 n12).mp h1
    have q2 : dist (T.points 1) (T.points 2) = dist (T.points 2) (T.points 0) :=
      (sq_eq_sq₀ n12 n20).mp h2
    refine ⟨dist (T.points 0) (T.points 1), ?_⟩
    intro i j hij
    have d01 := dist_comm (T.points 0) (T.points 1)
    have d12 := dist_comm (T.points 1) (T.points 2)
    have d20 := dist_comm (T.points 2) (T.points 0)
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith

/-! Tangency in coordinates. -/

lemma mem_iff (s : EuclideanGeometry.Sphere E) (hr : 0 ≤ s.radius) (p : E) :
    p ∈ s ↔ OnCircle (toRR p) (toRR s.center) s.radius := by
  rw [EuclideanGeometry.mem_sphere, OnCircle, ← dist_sq_toRR]
  exact ⟨fun h => by rw [h], fun h => (sq_eq_sq₀ dist_nonneg hr).mp h⟩

lemma exists_unique_iff (Q : ℝ × ℝ → Prop) : (∃! p : E, Q (toRR p)) ↔ ∃! X : ℝ × ℝ, Q X := by
  constructor
  · rintro ⟨p, hp, hu⟩
    refine ⟨toRR p, hp, fun X hX => ?_⟩
    have := hu (ofRR X) (by simpa using hX)
    rw [← this]; simp
  · rintro ⟨X, hX, hu⟩
    refine ⟨ofRR X, by simpa using hX, fun p hp => ?_⟩
    have := hu (toRR p) hp
    rw [← this]; simp

lemma tangent_iff (s₁ s₂ : EuclideanGeometry.Sphere E) (h₁ : 0 ≤ s₁.radius) (h₂ : 0 ≤ s₂.radius) :
    A.Tangent s₁ s₂ ↔
      Tangent (toRR s₁.center) s₁.radius (toRR s₂.center) s₂.radius := by
  unfold A.Tangent Tangent
  rw [← exists_unique_iff]
  simp only [mem_iff s₁ h₁, mem_iff s₂ h₂]

lemma tangent_symm (c₁ c₂ : ℝ × ℝ) (r₁ r₂ : ℝ) : Tangent c₁ r₁ c₂ r₂ ↔ Tangent c₂ r₂ c₁ r₁ := by
  unfold Tangent; simp only [and_comm]

lemma sqDist_comm (p q : ℝ × ℝ) : sqDist p q = sqDist q p := by
  simp only [sqDist]; ring

lemma internallyTangent_iff (s₁ s₂ : EuclideanGeometry.Sphere E) (h₁ : 0 ≤ s₁.radius)
    (h₂ : 0 ≤ s₂.radius) :
    A.InternallyTangent s₁ s₂ ↔
      InternallyTangent (toRR s₂.center) s₂.radius (toRR s₁.center) s₁.radius := by
  unfold A.InternallyTangent InternallyTangent
  rw [tangent_iff s₁ s₂ h₁ h₂, tangent_symm]
  apply and_congr Iff.rfl
  rw [sqDist_comm, ← dist_sq_toRR, ← sq_abs (s₂.radius - s₁.radius), abs_sub_comm,
    sq_eq_sq₀ dist_nonneg (abs_nonneg _)]


/-! ## Part 6: the two statements for one triangle of `E` -/

/-- Statement B's conclusion for one coordinate triangle. -/
def BBody (a b c : ℝ × ℝ) : Prop :=
  ∀ N : ℝ × ℝ, ∀ ρ : ℝ, IsNinePointCircle a b c N ρ →
      (∀ P r, IsExcircle a b c P r → Tangent N ρ P r) ∧
      (∀ P r, IsExcircle b c a P r → Tangent N ρ P r) ∧
      (∀ P r, IsExcircle c a b P r → Tangent N ρ P r) ∧
      (¬ Equilateral a b c → ∀ I r, IsIncircle a b c I r → InternallyTangent N ρ I r)

/-- Statement A's conclusion for one triangle. -/
def AInst {V P : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
    [NormedAddTorsor V P] (t : Affine.Triangle ℝ P) : Prop :=
  (∀ i : Fin 3, A.Tangent t.ninePointCircle (t.exsphere {i})) ∧
    (¬ t.Equilateral → A.InternallyTangent t.insphere t.ninePointCircle)

lemma hnpc (T : Affine.Triangle ℝ E) : 0 ≤ T.ninePointCircle.radius := (npc_isNPC T).1.le
lemma hexr (T : Affine.Triangle ℝ E) (i : Fin 3) : 0 ≤ (T.exsphere {i}).radius :=
  T.exradius_nonneg {i}
lemma hinr (T : Affine.Triangle ℝ E) : 0 ≤ T.insphere.radius := T.inradius_pos.le

lemma bbody_iff (T : Affine.Triangle ℝ E) : BBody (cc T 0) (cc T 1) (cc T 2) ↔ AInst T := by
  constructor
  · intro h
    have h0 := h _ _ (npc_isNPC T)
    obtain ⟨e0, e1, e2, ei⟩ := h0
    refine ⟨?_, ?_⟩
    · intro i
      rw [tangent_iff _ _ (hnpc T) (hexr T i)]
      fin_cases i
      · exact e0 _ _ ((excircle_iff T 0 _ _).mpr ⟨rfl, rfl⟩)
      · exact e1 _ _ ((excircle_iff T 1 _ _).mpr ⟨rfl, rfl⟩)
      · exact e2 _ _ ((excircle_iff T 2 _ _).mpr ⟨rfl, rfl⟩)
    · intro hne
      rw [internallyTangent_iff _ _ (hinr T) (hnpc T)]
      exact ei (fun hq => hne ((equilateral_iff T).mpr hq)) _ _ ((incircle_iff T _ _).mpr ⟨rfl, rfl⟩)
  · rintro ⟨h1, h2⟩ N ρ hN
    obtain ⟨rfl, rfl⟩ := (npc_iff T N ρ).mp hN
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro P r hP
      obtain ⟨rfl, rfl⟩ := (excircle_iff T 0 P r).mp hP
      exact (tangent_iff _ _ (hnpc T) (hexr T 0)).mp (h1 0)
    · intro P r hP
      obtain ⟨rfl, rfl⟩ := (excircle_iff T 1 P r).mp hP
      exact (tangent_iff _ _ (hnpc T) (hexr T 1)).mp (h1 1)
    · intro P r hP
      obtain ⟨rfl, rfl⟩ := (excircle_iff T 2 P r).mp hP
      exact (tangent_iff _ _ (hnpc T) (hexr T 2)).mp (h1 2)
    · intro hne I r hI
      obtain ⟨rfl, rfl⟩ := (incircle_iff T I r).mp hI
      exact (internallyTangent_iff _ _ (hinr T) (hnpc T)).mp
        (h2 (fun hq => hne ((equilateral_iff T).mp hq)))


/-! ## Part 7: transport along an isometry -/

section Transport

variable {V P V₂ P₂ : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P] [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [MetricSpace P₂]
  [NormedAddTorsor V₂ P₂]

/-- The image of a sphere under an isometry. -/
def sphMap (f : P ≃ᵃⁱ[ℝ] P₂) (s : EuclideanGeometry.Sphere P) : EuclideanGeometry.Sphere P₂ :=
  ⟨f s.center, s.radius⟩

lemma mem_sphMap (f : P ≃ᵃⁱ[ℝ] P₂) (s : EuclideanGeometry.Sphere P) (p : P) :
    f p ∈ sphMap f s ↔ p ∈ s := by
  simp only [EuclideanGeometry.mem_sphere, sphMap, AffineIsometryEquiv.dist_map]

lemma tangent_sphMap (f : P ≃ᵃⁱ[ℝ] P₂) (s₁ s₂ : EuclideanGeometry.Sphere P) :
    A.Tangent (sphMap f s₁) (sphMap f s₂) ↔ A.Tangent s₁ s₂ := by
  unfold A.Tangent
  constructor
  · rintro ⟨q, hq, hu⟩
    obtain ⟨p, rfl⟩ := f.surjective q
    refine ⟨p, by simpa [mem_sphMap] using hq, fun p' hp' => ?_⟩
    exact f.injective (hu (f p') (by simpa [mem_sphMap] using hp'))
  · rintro ⟨p, hp, hu⟩
    refine ⟨f p, by simpa [mem_sphMap] using hp, fun q hq => ?_⟩
    obtain ⟨p', rfl⟩ := f.surjective q
    rw [hu p' (by simpa [mem_sphMap] using hq)]

lemma intTangent_sphMap (f : P ≃ᵃⁱ[ℝ] P₂) (s₁ s₂ : EuclideanGeometry.Sphere P) :
    A.InternallyTangent (sphMap f s₁) (sphMap f s₂) ↔ A.InternallyTangent s₁ s₂ := by
  unfold A.InternallyTangent
  rw [tangent_sphMap]
  simp only [sphMap, AffineIsometryEquiv.dist_map]

lemma ainst_map (f : P ≃ᵃⁱ[ℝ] P₂) (t : Affine.Triangle ℝ P) :
    AInst (t.map f.toAffineIsometry.toAffineMap f.toAffineIsometry.injective) ↔ AInst t := by
  have hn : (t.map f.toAffineIsometry.toAffineMap f.toAffineIsometry.injective).ninePointCircle =
      sphMap f t.ninePointCircle := by
    rw [Affine.Simplex.ninePointCircle_map]; rfl
  have hx : ∀ i : Fin 3,
      (t.map f.toAffineIsometry.toAffineMap f.toAffineIsometry.injective).exsphere {i} =
        sphMap f (t.exsphere {i}) := by
    intro i
    have hex : t.ExcenterExists {i} := t.excenterExists_singleton i
    have h1 := hex.excenter_map f.toAffineIsometry
    have h2 := congrFun (t.exradius_map f.toAffineIsometry) {i}
    ext
    · exact h1
    · exact h2
  have hi : (t.map f.toAffineIsometry.toAffineMap f.toAffineIsometry.injective).insphere =
      sphMap f t.insphere := by
    have hex : t.ExcenterExists ∅ := t.excenterExists_empty
    have h1 := hex.excenter_map f.toAffineIsometry
    have h2 := congrFun (t.exradius_map f.toAffineIsometry) ∅
    ext
    · exact h1
    · exact h2
  have hq : (t.map f.toAffineIsometry.toAffineMap f.toAffineIsometry.injective).Equilateral ↔
      t.Equilateral := by
    constructor
    · rintro ⟨r, hr⟩
      exact ⟨r, fun i j hij => by simpa using hr i j hij⟩
    · rintro ⟨r, hr⟩
      exact ⟨r, fun i j hij => by simpa using hr i j hij⟩
  unfold AInst
  rw [hn, hi, hq]
  simp only [hx, tangent_sphMap, intTangent_sphMap]

end Transport


/-! ## Part 8: the equivalence -/

lemma triOf_indep (a b c : ℝ × ℝ) (hD : cross a b c ≠ 0) :
    AffineIndependent ℝ ![ofRR a, ofRR b, ofRR c] := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw hv i
  rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw (0 : E),
    Finset.weightedVSubOfPoint_apply] at hv
  have h0 := congrArg (fun v : E => v 0) hv
  have h1 := congrArg (fun v : E => v 1) hv
  simp [Fin.sum_univ_three, ofRR] at h0 h1 hw
  have hw0 : w 0 = -(w 1) - w 2 := by linarith
  rw [hw0] at h0 h1
  have e1 : w 1 * cross a b c = 0 := by
    simp only [cross]; linear_combination (c.2 - a.2) * h0 - (c.1 - a.1) * h1
  have e2 : w 2 * cross a b c = 0 := by
    simp only [cross]; linear_combination (b.1 - a.1) * h1 - (b.2 - a.2) * h0
  have w1 : w 1 = 0 := (mul_eq_zero.mp e1).resolve_right hD
  have w2 : w 2 = 0 := (mul_eq_zero.mp e2).resolve_right hD
  fin_cases i <;> simp <;> linarith

/-- The triangle of `E` with the given coordinates. -/
noncomputable def triOf (a b c : ℝ × ℝ) (hD : cross a b c ≠ 0) : Affine.Triangle ℝ E :=
  ⟨![ofRR a, ofRR b, ofRR c], triOf_indep a b c hD⟩

lemma triOf_cc (a b c : ℝ × ℝ) (hD : cross a b c ≠ 0) :
    cc (triOf a b c hD) 0 = a ∧ cc (triOf a b c hD) 1 = b ∧ cc (triOf a b c hD) 2 = c := by
  simp [cc, triOf]

end TuriMath.Feuerbach.Equiv

namespace TuriMath.Feuerbach

open Equiv in
/-- Statements A and B of Feuerbach's theorem are equivalent. -/
theorem equiv : A.Statement ↔ B.Statement := by
  constructor
  · intro hA a b c hD N ρ hN
    obtain ⟨e0, e1, e2⟩ := triOf_cc a b c hD
    have h := (bbody_iff (triOf a b c hD)).mpr (hA E E (triOf a b c hD))
    rw [e0, e1, e2] at h
    exact h N ρ hN
  · intro hB V P _ _ _ _ hfin t
    have h2 : Module.finrank ℝ V = 2 := hfin.out
    haveI : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
    let e : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      ((stdOrthonormalBasis ℝ V).reindex (finCongr h2)).repr
    let f : P ≃ᵃⁱ[ℝ] E :=
      (AffineIsometryEquiv.vaddConst ℝ (t.points 0)).symm.trans e.toAffineIsometryEquiv
    let T := t.map f.toAffineIsometry.toAffineMap f.toAffineIsometry.injective
    have hT : BBody (cc T 0) (cc T 1) (cc T 2) :=
      hB (cc T 0) (cc T 1) (cc T 2) (Dt_ne T)
    exact (ainst_map f t).mp ((bbody_iff T).mp hT)

end TuriMath.Feuerbach
