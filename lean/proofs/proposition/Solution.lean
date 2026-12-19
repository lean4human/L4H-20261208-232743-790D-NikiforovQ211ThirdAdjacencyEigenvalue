import Target

private lemma tang_poly_ineq (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t ≤ 2 / 3 + 7 / 18 * (2 * t ^ 2 - 1) - 1 / 18 * (8 * t ^ 4 - 8 * t ^ 2 + 1) := by
  have h : 0 ≤ (1 - t) * (t + 2) * (2 * t - 1) ^ 2 / 9 := by positivity
  linarith [show 2 / 3 + 7 / 18 * (2 * t ^ 2 - 1) - 1 / 18 * (8 * t ^ 4 - 8 * t ^ 2 + 1) - t =
      (1 - t) * (t + 2) * (2 * t - 1) ^ 2 / 9 by ring]

private lemma tang_unit_ineq (x1 y1 x2 y2 : ℝ)
    (h1 : x1 ^ 2 + y1 ^ 2 = 1) (h2 : x2 ^ 2 + y2 ^ 2 = 1) :
    |x1 * x2 + y1 * y2| ≤
      2 / 3 +
      7 / 18 * ((x1 ^ 2 - y1 ^ 2) * (x2 ^ 2 - y2 ^ 2) + (2 * x1 * y1) * (2 * x2 * y2)) -
      1 / 18 * (((x1 ^ 2 - y1 ^ 2) ^ 2 - (2 * x1 * y1) ^ 2) *
                  ((x2 ^ 2 - y2 ^ 2) ^ 2 - (2 * x2 * y2) ^ 2) +
                (2 * (x1 ^ 2 - y1 ^ 2) * (2 * x1 * y1)) *
                  (2 * (x2 ^ 2 - y2 ^ 2) * (2 * x2 * y2))) := by
  set t := |x1 * x2 + y1 * y2|
  have ht0 : 0 ≤ t := abs_nonneg _
  have hcs : (x1 * x2 + y1 * y2) ^ 2 ≤ 1 := by
    have hsq : 0 ≤ (x1 * y2 - y1 * x2) ^ 2 := sq_nonneg _
    nlinarith [show (x1 * x2 + y1 * y2) ^ 2 + (x1 * y2 - y1 * x2) ^ 2 =
        (x1 ^ 2 + y1 ^ 2) * (x2 ^ 2 + y2 ^ 2) by ring]
  have ht1 : t ≤ 1 := by
    have : t ^ 2 ≤ 1 ^ 2 := by simpa [t, sq_abs] using hcs
    nlinarith
  have ht2 : t ^ 2 = (x1 * x2 + y1 * y2) ^ 2 := sq_abs _
  have hd : 2 * t ^ 2 - 1 =
      (x1 ^ 2 - y1 ^ 2) * (x2 ^ 2 - y2 ^ 2) + (2 * x1 * y1) * (2 * x2 * y2) := by
    rw [ht2]
    nlinarith [show 2 * (x1 * x2 + y1 * y2) ^ 2 - (x1 ^ 2 + y1 ^ 2) * (x2 ^ 2 + y2 ^ 2) =
        (x1 ^ 2 - y1 ^ 2) * (x2 ^ 2 - y2 ^ 2) + (2 * x1 * y1) * (2 * x2 * y2) by ring]
  have hq : 8 * t ^ 4 - 8 * t ^ 2 + 1 =
      ((x1 ^ 2 - y1 ^ 2) ^ 2 - (2 * x1 * y1) ^ 2) *
        ((x2 ^ 2 - y2 ^ 2) ^ 2 - (2 * x2 * y2) ^ 2) +
      (2 * (x1 ^ 2 - y1 ^ 2) * (2 * x1 * y1)) *
        (2 * (x2 ^ 2 - y2 ^ 2) * (2 * x2 * y2)) := by
    set a1 := x1 ^ 2 - y1 ^ 2
    set b1 := 2 * x1 * y1
    set a2 := x2 ^ 2 - y2 ^ 2
    set b2 := 2 * x2 * y2
    have ha1 : a1 ^ 2 + b1 ^ 2 = 1 := by
      nlinarith [show a1 ^ 2 + b1 ^ 2 = (x1 ^ 2 + y1 ^ 2) ^ 2 by ring]
    have ha2 : a2 ^ 2 + b2 ^ 2 = 1 := by
      nlinarith [show a2 ^ 2 + b2 ^ 2 = (x2 ^ 2 + y2 ^ 2) ^ 2 by ring]
    have hq1 : 2 * (2 * t ^ 2 - 1) ^ 2 - 1 = 8 * t ^ 4 - 8 * t ^ 2 + 1 := by ring
    rw [← hq1, hd]
    nlinarith [show 2 * (a1 * a2 + b1 * b2) ^ 2 - (a1 ^ 2 + b1 ^ 2) * (a2 ^ 2 + b2 ^ 2) =
        (a1 ^ 2 - b1 ^ 2) * (a2 ^ 2 - b2 ^ 2) + (2 * a1 * b1) * (2 * a2 * b2) by ring]
  linarith [tang_poly_ineq t ht0 ht1]

private lemma tang_l1_bound {n : ℕ} (u1 u2 : Fin n → ℝ)
    (hu1 : ∑ i : Fin n, u1 i ^ 2 = 1)
    (hu2 : ∑ i : Fin n, u2 i ^ 2 = 1)
    (hu12 : ∑ i : Fin n, u1 i * u2 i = 0) :
    ∑ i : Fin n, ∑ j : Fin n, |u1 i * u1 j + u2 i * u2 j| ≤ 4 * (n : ℝ) / 3 := by
  let c : Fin n → ℝ := fun i => Real.sqrt (u1 i ^ 2 + u2 i ^ 2)
  let x : Fin n → ℝ := fun i => if c i = 0 then 1 else u1 i / c i
  let y : Fin n → ℝ := fun i => if c i = 0 then 0 else u2 i / c i
  let a : Fin n → ℝ := fun i => x i ^ 2 - y i ^ 2
  let b : Fin n → ℝ := fun i => 2 * x i * y i
  let p : Fin n → ℝ := fun i => a i ^ 2 - b i ^ 2
  let r : Fin n → ℝ := fun i => 2 * a i * b i
  have hc_nonneg : ∀ i, 0 ≤ c i := fun i => Real.sqrt_nonneg _
  have hc_sq : ∀ i, c i ^ 2 = u1 i ^ 2 + u2 i ^ 2 := fun i =>
    Real.sq_sqrt (by positivity)
  have hxy_unit : ∀ i, x i ^ 2 + y i ^ 2 = 1 := by
    intro i
    by_cases h0 : c i = 0
    · simp [x, y, h0]
    · simp only [x, y, h0, ↓reduceIte]
      have hsq : c i ^ 2 = u1 i ^ 2 + u2 i ^ 2 := hc_sq i
      field_simp [h0]
      linarith
  have hcx : ∀ i, c i * x i = u1 i := by
    intro i
    by_cases h0 : c i = 0
    · have hsq : u1 i ^ 2 + u2 i ^ 2 = 0 := by rw [← hc_sq i, h0]; norm_num
      have hu10 : u1 i = 0 := by nlinarith [sq_nonneg (u1 i), sq_nonneg (u2 i)]
      simp [x, h0, hu10]
    · simp only [x, h0, ↓reduceIte]
      exact mul_div_cancel₀ _ h0
  have hcy : ∀ i, c i * y i = u2 i := by
    intro i
    by_cases h0 : c i = 0
    · have hsq : u1 i ^ 2 + u2 i ^ 2 = 0 := by rw [← hc_sq i, h0]; norm_num
      have hu20 : u2 i = 0 := by nlinarith [sq_nonneg (u1 i), sq_nonneg (u2 i)]
      simp [y, h0, hu20]
    · simp only [y, h0, ↓reduceIte]
      exact mul_div_cancel₀ _ h0
  have hab_unit : ∀ i, a i ^ 2 + b i ^ 2 = 1 := by
    intro i
    have h1 := hxy_unit i
    dsimp [a, b]
    nlinarith [show (x i ^ 2 - y i ^ 2) ^ 2 + (2 * x i * y i) ^ 2 = (x i ^ 2 + y i ^ 2) ^ 2 by ring]
  have hsum_c2 : ∑ i : Fin n, c i ^ 2 = 2 := by
    calc ∑ i : Fin n, c i ^ 2
        = ∑ i : Fin n, (u1 i ^ 2 + u2 i ^ 2) := Finset.sum_congr rfl (fun i _ => hc_sq i)
      _ = (∑ i : Fin n, u1 i ^ 2) + ∑ i : Fin n, u2 i ^ 2 := Finset.sum_add_distrib
      _ = 2 := by linarith
  have hsum_c2a : ∑ i : Fin n, c i ^ 2 * a i = 0 := by
    have hterm : ∀ i, c i ^ 2 * a i = u1 i ^ 2 - u2 i ^ 2 := by
      intro i
      rw [← hcx i, ← hcy i]
      dsimp [a]
      ring
    calc ∑ i : Fin n, c i ^ 2 * a i
        = ∑ i : Fin n, (u1 i ^ 2 - u2 i ^ 2) := Finset.sum_congr rfl (fun i _ => hterm i)
      _ = (∑ i : Fin n, u1 i ^ 2) - ∑ i : Fin n, u2 i ^ 2 := Finset.sum_sub_distrib _ _
      _ = 0 := by linarith
  have hsum_c2b : ∑ i : Fin n, c i ^ 2 * b i = 0 := by
    have hterm : ∀ i, c i ^ 2 * b i = 2 * (u1 i * u2 i) := by
      intro i
      rw [← hcx i, ← hcy i]
      dsimp [b]
      ring
    calc ∑ i : Fin n, c i ^ 2 * b i
        = ∑ i : Fin n, 2 * (u1 i * u2 i) := Finset.sum_congr rfl (fun i _ => hterm i)
      _ = 2 * ∑ i : Fin n, u1 i * u2 i := by rw [← Finset.mul_sum]
      _ = 0 := by rw [hu12]; ring
  set C : ℝ := ∑ i : Fin n, c i
  set Sa : ℝ := ∑ i : Fin n, c i * a i
  set Sb : ℝ := ∑ i : Fin n, c i * b i
  set Tp : ℝ := ∑ i : Fin n, c i * p i
  set Tr : ℝ := ∑ i : Fin n, c i * r i
  have hBessel : C ^ 2 + Sa ^ 2 + Sb ^ 2 ≤ 2 * (n : ℝ) := by
    have hnonneg : 0 ≤ ∑ i : Fin n,
        ((1 - C / 2 * c i - Sa / 2 * (c i * a i) - Sb / 2 * (c i * b i)) ^ 2 +
         (Sb / 2 * (c i * a i) - Sa / 2 * (c i * b i)) ^ 2) :=
      Finset.sum_nonneg (fun i _ => by positivity)
    have hexp : ∀ i : Fin n,
        (1 - C / 2 * c i - Sa / 2 * (c i * a i) - Sb / 2 * (c i * b i)) ^ 2 +
        (Sb / 2 * (c i * a i) - Sa / 2 * (c i * b i)) ^ 2 =
        1 - C * c i - Sa * (c i * a i) - Sb * (c i * b i) +
        (C ^ 2 / 4 + (Sa ^ 2 + Sb ^ 2) / 4) * c i ^ 2 +
        (C * Sa / 2) * (c i ^ 2 * a i) + (C * Sb / 2) * (c i ^ 2 * b i) := by
      intro i
      have hring :
          (1 - C / 2 * c i - Sa / 2 * (c i * a i) - Sb / 2 * (c i * b i)) ^ 2 +
          (Sb / 2 * (c i * a i) - Sa / 2 * (c i * b i)) ^ 2 =
          1 - C * c i - Sa * (c i * a i) - Sb * (c i * b i) +
          (C ^ 2 / 4) * c i ^ 2 + (Sa ^ 2 + Sb ^ 2) / 4 * c i ^ 2 * (a i ^ 2 + b i ^ 2) +
          (C * Sa / 2) * (c i ^ 2 * a i) + (C * Sb / 2) * (c i ^ 2 * b i) := by ring
      rw [hring, hab_unit i]
      ring
    have hsum_eq :
        ∑ i : Fin n,
          ((1 - C / 2 * c i - Sa / 2 * (c i * a i) - Sb / 2 * (c i * b i)) ^ 2 +
           (Sb / 2 * (c i * a i) - Sa / 2 * (c i * b i)) ^ 2) =
        (n : ℝ) - (C ^ 2 + Sa ^ 2 + Sb ^ 2) / 2 := by
      rw [Finset.sum_congr rfl (fun i _ => hexp i)]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      rw [hsum_c2, hsum_c2a, hsum_c2b]
      change (n : ℝ) - C * C - Sa * Sa - Sb * Sb +
        (C ^ 2 / 4 + (Sa ^ 2 + Sb ^ 2) / 4) * 2 + C * Sa / 2 * 0 + C * Sb / 2 * 0 =
        (n : ℝ) - (C ^ 2 + Sa ^ 2 + Sb ^ 2) / 2
      ring
    linarith
  have hpoint : ∀ i j : Fin n,
      |u1 i * u1 j + u2 i * u2 j| ≤
        2 / 3 * (c i * c j) +
        7 / 18 * ((c i * a i) * (c j * a j) + (c i * b i) * (c j * b j)) -
        1 / 18 * ((c i * p i) * (c j * p j) + (c i * r i) * (c j * r j)) := by
    intro i j
    have hprod : u1 i * u1 j + u2 i * u2 j = c i * c j * (x i * x j + y i * y j) := by
      rw [← hcx i, ← hcx j, ← hcy i, ← hcy j]; ring
    rw [hprod, abs_mul, abs_of_nonneg (mul_nonneg (hc_nonneg i) (hc_nonneg j))]
    have hineq := tang_unit_ineq (x i) (y i) (x j) (y j) (hxy_unit i) (hxy_unit j)
    have hmul := mul_le_mul_of_nonneg_left hineq (mul_nonneg (hc_nonneg i) (hc_nonneg j))
    dsimp [a, b, p, r] at hmul ⊢
    linarith
  have hsum_le :
      ∑ i : Fin n, ∑ j : Fin n, |u1 i * u1 j + u2 i * u2 j| ≤
      ∑ i : Fin n, ∑ j : Fin n,
        (2 / 3 * (c i * c j) +
         7 / 18 * ((c i * a i) * (c j * a j) + (c i * b i) * (c j * b j)) -
         1 / 18 * ((c i * p i) * (c j * p j) + (c i * r i) * (c j * r j))) :=
    Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hpoint i j))
  have hrhs :
      ∑ i : Fin n, ∑ j : Fin n,
        (2 / 3 * (c i * c j) +
         7 / 18 * ((c i * a i) * (c j * a j) + (c i * b i) * (c j * b j)) -
         1 / 18 * ((c i * p i) * (c j * p j) + (c i * r i) * (c j * r j))) =
      2 / 3 * C ^ 2 + 7 / 18 * (Sa ^ 2 + Sb ^ 2) - 1 / 18 * (Tp ^ 2 + Tr ^ 2) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    change 2 / 3 * (C * C) + 7 / 18 * (Sa * Sa + Sb * Sb) - 1 / 18 * (Tp * Tp + Tr * Tr) =
      2 / 3 * C ^ 2 + 7 / 18 * (Sa ^ 2 + Sb ^ 2) - 1 / 18 * (Tp ^ 2 + Tr ^ 2)
    ring
  have hTpTr : 0 ≤ Tp ^ 2 + Tr ^ 2 := by positivity
  have hSaSb : 0 ≤ Sa ^ 2 + Sb ^ 2 := by positivity
  linarith

private lemma exists_two_orthonormal_perp (s0 s1 s2 : ℝ) :
    ∃ (a0 a1 a2 b0 b1 b2 : ℝ),
      a0 ^ 2 + a1 ^ 2 + a2 ^ 2 = 1 ∧
      b0 ^ 2 + b1 ^ 2 + b2 ^ 2 = 1 ∧
      a0 * b0 + a1 * b1 + a2 * b2 = 0 ∧
      a0 * s0 + a1 * s1 + a2 * s2 = 0 ∧
      b0 * s0 + b1 * s1 + b2 * s2 = 0 := by
  by_cases h01 : s0 = 0 ∧ s1 = 0
  · refine ⟨1, 0, 0, 0, 1, 0, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [h01.1, h01.2]
  · have hr2_pos : 0 < s0 ^ 2 + s1 ^ 2 := by
      by_contra h
      push Not at h
      have hs0 : s0 = 0 := by nlinarith [sq_nonneg s0, sq_nonneg s1]
      have hs1 : s1 = 0 := by nlinarith [sq_nonneg s0, sq_nonneg s1]
      exact h01 ⟨hs0, hs1⟩
    set r := Real.sqrt (s0 ^ 2 + s1 ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hr2_pos
    have hr_sq : r ^ 2 = s0 ^ 2 + s1 ^ 2 := Real.sq_sqrt (le_of_lt hr2_pos)
    have hR2_pos : 0 < s0 ^ 2 + s1 ^ 2 + s2 ^ 2 := by positivity
    set R := Real.sqrt (s0 ^ 2 + s1 ^ 2 + s2 ^ 2)
    have hR_pos : 0 < R := Real.sqrt_pos.mpr hR2_pos
    have hR_sq : R ^ 2 = s0 ^ 2 + s1 ^ 2 + s2 ^ 2 := Real.sq_sqrt (le_of_lt hR2_pos)
    refine ⟨-s1 / r, s0 / r, 0, s0 * s2 / (r * R), s1 * s2 / (r * R), -r / R,
      ?_, ?_, ?_, ?_, ?_⟩
    · field_simp [ne_of_gt hr_pos]
      linarith
    · field_simp [ne_of_gt hr_pos, ne_of_gt hR_pos]
      rw [hR_sq, ← hr_sq]
      ring
    · field_simp [ne_of_gt hr_pos, ne_of_gt hR_pos]
      ring
    · field_simp [ne_of_gt hr_pos]
      ring
    · field_simp [ne_of_gt hr_pos, ne_of_gt hR_pos]
      rw [hr_sq]
      ring

private lemma lambdaThree_le_third_sub_one {n : ℕ} (hn : 3 ≤ n) (G : SimpleGraph (Fin n)) :
    NikiforovQ211.lambdaThree hn G ≤ (n : ℝ) / 3 - 1 := by
  classical
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  let A : Matrix (Fin n) (Fin n) ℝ := G.adjMatrix ℝ
  have hA : A.IsHermitian := G.isHermitian_adjMatrix ℝ
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  have hcard : 3 ≤ Fintype.card (Fin n) := by simpa [Fintype.card_fin] using hn
  let k0 : Fin (Fintype.card (Fin n)) := ⟨0, by omega⟩
  let k1 : Fin (Fintype.card (Fin n)) := ⟨1, by omega⟩
  let k2 : Fin (Fintype.card (Fin n)) := ⟨2, by omega⟩
  have hk01 : k0 ≠ k1 := by intro h; have := congrArg Fin.val h; simp [k0, k1] at this
  have hk02 : k0 ≠ k2 := by intro h; have := congrArg Fin.val h; simp [k0, k2] at this
  have hk12 : k1 ≠ k2 := by intro h; have := congrArg Fin.val h; simp [k1, k2] at this
  let μ0 : ℝ := hA.eigenvalues₀ k0
  let μ1 : ℝ := hA.eigenvalues₀ k1
  let μ2 : ℝ := hA.eigenvalues₀ k2
  have hμ02 : μ2 ≤ μ0 := hA.eigenvalues₀_antitone (show k0 ≤ k2 by show (0 : ℕ) ≤ 2; omega)
  have hμ12 : μ2 ≤ μ1 := hA.eigenvalues₀_antitone (show k1 ≤ k2 by show (1 : ℕ) ≤ 2; omega)
  have hlam : NikiforovQ211.lambdaThree hn G = μ2 := by
    unfold NikiforovQ211.lambdaThree
    congr 1
  rw [hlam]
  let b := hA.eigenvectorBasis
  let v0 : Fin n → ℝ := (b (e k0)).ofLp
  let v1 : Fin n → ℝ := (b (e k1)).ofLp
  let v2 : Fin n → ℝ := (b (e k2)).ofLp
  have hdot : ∀ x y : Fin n, ∑ i : Fin n, (b x).ofLp i * (b y).ofLp i = if x = y then 1 else 0 := by
    intro x y
    have hinner : inner ℝ (b x) (b y) = if x = y then 1 else 0 := by
      by_cases hxy : x = y
      · subst hxy
        simp only [↓reduceIte, real_inner_self_eq_norm_sq, b.orthonormal.1 x, one_pow]
      · simp only [hxy, ↓reduceIte]
        exact b.orthonormal.2 hxy
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hinner
    simp only [star_trivial, dotProduct] at hinner
    have hcomm : ∑ i : Fin n, (b x).ofLp i * (b y).ofLp i =
        ∑ i : Fin n, (b y).ofLp i * (b x).ofLp i :=
      Finset.sum_congr rfl (fun i _ => mul_comm _ _)
    rw [hcomm]
    exact hinner
  have hv00 : ∑ i : Fin n, v0 i * v0 i = 1 := by simpa [v0] using hdot (e k0) (e k0)
  have hv11 : ∑ i : Fin n, v1 i * v1 i = 1 := by simpa [v1] using hdot (e k1) (e k1)
  have hv22 : ∑ i : Fin n, v2 i * v2 i = 1 := by simpa [v2] using hdot (e k2) (e k2)
  have hv01 : ∑ i : Fin n, v0 i * v1 i = 0 := by
    simpa [v0, v1, e.injective.ne hk01] using hdot (e k0) (e k1)
  have hv02 : ∑ i : Fin n, v0 i * v2 i = 0 := by
    simpa [v0, v2, e.injective.ne hk02] using hdot (e k0) (e k2)
  have hv12 : ∑ i : Fin n, v1 i * v2 i = 0 := by
    simpa [v1, v2, e.injective.ne hk12] using hdot (e k1) (e k2)
  have hev_eq : ∀ k : Fin (Fintype.card (Fin n)), hA.eigenvalues (e k) = hA.eigenvalues₀ k := by
    intro k
    unfold Matrix.IsHermitian.eigenvalues
    simp [e]
  have hAv : ∀ k : Fin (Fintype.card (Fin n)),
      A.mulVec (b (e k)).ofLp = hA.eigenvalues₀ k • (b (e k)).ofLp := by
    intro k
    rw [← hev_eq k]
    exact hA.mulVec_eigenvectorBasis (e k)
  obtain ⟨a0, a1, a2, b0, b1, b2, ha_norm, hb_norm, hab_orth, ha_sum, hb_sum⟩ :=
    exists_two_orthonormal_perp (∑ i : Fin n, v0 i) (∑ i : Fin n, v1 i) (∑ i : Fin n, v2 i)
  let u1 : Fin n → ℝ := fun i => a0 * v0 i + a1 * v1 i + a2 * v2 i
  let u2 : Fin n → ℝ := fun i => b0 * v0 i + b1 * v1 i + b2 * v2 i
  have hsum_u1 : ∑ i : Fin n, u1 i = 0 := by
    simp only [u1, Finset.sum_add_distrib, ← Finset.mul_sum]; linarith
  have hsum_u2 : ∑ i : Fin n, u2 i = 0 := by
    simp only [u2, Finset.sum_add_distrib, ← Finset.mul_sum]; linarith
  have hu1_sq : ∑ i : Fin n, u1 i ^ 2 = 1 := by
    have h1 : ∀ i, u1 i ^ 2 =
        a0 ^ 2 * (v0 i * v0 i) + a1 ^ 2 * (v1 i * v1 i) + a2 ^ 2 * (v2 i * v2 i) +
        (2 * a0 * a1) * (v0 i * v1 i) + (2 * a0 * a2) * (v0 i * v2 i) +
        (2 * a1 * a2) * (v1 i * v2 i) := fun i => by dsimp [u1]; ring
    simp_rw [h1]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hv00, hv11, hv22, hv01, hv02, hv12]
    linarith
  have hu2_sq : ∑ i : Fin n, u2 i ^ 2 = 1 := by
    have h1 : ∀ i, u2 i ^ 2 =
        b0 ^ 2 * (v0 i * v0 i) + b1 ^ 2 * (v1 i * v1 i) + b2 ^ 2 * (v2 i * v2 i) +
        (2 * b0 * b1) * (v0 i * v1 i) + (2 * b0 * b2) * (v0 i * v2 i) +
        (2 * b1 * b2) * (v1 i * v2 i) := fun i => by dsimp [u2]; ring
    simp_rw [h1]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hv00, hv11, hv22, hv01, hv02, hv12]
    linarith
  have hu12 : ∑ i : Fin n, u1 i * u2 i = 0 := by
    have h1 : ∀ i, u1 i * u2 i =
        (a0 * b0) * (v0 i * v0 i) + (a1 * b1) * (v1 i * v1 i) + (a2 * b2) * (v2 i * v2 i) +
        (a0 * b1 + a1 * b0) * (v0 i * v1 i) + (a0 * b2 + a2 * b0) * (v0 i * v2 i) +
        (a1 * b2 + a2 * b1) * (v1 i * v2 i) := fun i => by dsimp [u1, u2]; ring
    simp_rw [h1]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hv00, hv11, hv22, hv01, hv02, hv12]
    linarith
  have hquad : ∀ c0 c1 c2 : ℝ, c0 ^ 2 + c1 ^ 2 + c2 ^ 2 = 1 →
      μ2 ≤ ∑ i : Fin n, ∑ j : Fin n, A i j * (c0 * v0 i + c1 * v1 i + c2 * v2 i) *
        (c0 * v0 j + c1 * v1 j + c2 * v2 j) := by
    intro c0 c1 c2 hc
    set w : Fin n → ℝ := fun i => c0 * v0 i + c1 * v1 i + c2 * v2 i
    have hAw : A.mulVec w = fun i => c0 * μ0 * v0 i + c1 * μ1 * v1 i + c2 * μ2 * v2 i := by
      have hw_eq : w = c0 • v0 + c1 • v1 + c2 • v2 := by
        ext i; simp [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hw_eq, Matrix.mulVec_add, Matrix.mulVec_add,
          Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul]
      have h0 := hAv k0; have h1 := hAv k1; have h2 := hAv k2
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [congr_fun h0 i, congr_fun h1 i, congr_fun h2 i]
      simp only [Pi.smul_apply, smul_eq_mul, μ0, μ1, μ2, v0, v1, v2]
      ring
    have hsum_eq :
        ∑ i : Fin n, ∑ j : Fin n, A i j * w i * w j = ∑ i : Fin n, w i * (A.mulVec w) i := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => by ring)
    rw [hsum_eq, hAw]
    have hexp : ∀ i, w i * (c0 * μ0 * v0 i + c1 * μ1 * v1 i + c2 * μ2 * v2 i) =
        (c0 ^ 2 * μ0) * (v0 i * v0 i) + (c1 ^ 2 * μ1) * (v1 i * v1 i) +
        (c2 ^ 2 * μ2) * (v2 i * v2 i) +
        (c0 * c1 * (μ0 + μ1)) * (v0 i * v1 i) + (c0 * c2 * (μ0 + μ2)) * (v0 i * v2 i) +
        (c1 * c2 * (μ1 + μ2)) * (v1 i * v2 i) := fun i => by dsimp [w]; ring
    simp_rw [hexp]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hv00, hv11, hv22, hv01, hv02, hv12]
    have h0 : c0 ^ 2 * μ2 ≤ c0 ^ 2 * μ0 := mul_le_mul_of_nonneg_left hμ02 (sq_nonneg _)
    have h1 : c1 ^ 2 * μ2 ≤ c1 ^ 2 * μ1 := mul_le_mul_of_nonneg_left hμ12 (sq_nonneg _)
    have hsum : (c0 ^ 2 + c1 ^ 2 + c2 ^ 2) * μ2 = μ2 := by rw [hc, one_mul]
    linarith
  have hAu1 : μ2 ≤ ∑ i : Fin n, ∑ j : Fin n, A i j * u1 i * u1 j := hquad a0 a1 a2 ha_norm
  have hAu2 : μ2 ≤ ∑ i : Fin n, ∑ j : Fin n, A i j * u2 i * u2 j := hquad b0 b1 b2 hb_norm
  let q : Fin n → Fin n → ℝ := fun i j => u1 i * u1 j + u2 i * u2 j
  have hAq : 2 * μ2 ≤ ∑ i : Fin n, ∑ j : Fin n, A i j * q i j := by
    have h1 : ∑ i : Fin n, ∑ j : Fin n, A i j * q i j =
        (∑ i : Fin n, ∑ j : Fin n, A i j * u1 i * u1 j) +
        (∑ i : Fin n, ∑ j : Fin n, A i j * u2 i * u2 j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => by dsimp [q]; ring)
    linarith
  have hq_sum : ∑ i : Fin n, ∑ j : Fin n, q i j = 0 := by
    have h1 : ∀ f : Fin n → ℝ, ∑ i : Fin n, ∑ j : Fin n, f i * f j = (∑ i : Fin n, f i) ^ 2 := by
      intro f
      have : ∀ i, ∑ j : Fin n, f i * f j = f i * ∑ j : Fin n, f j := fun i => (Finset.mul_sum _ _ _).symm
      simp_rw [this, ← Finset.sum_mul, sq]
    simp only [q, Finset.sum_add_distrib, h1, hsum_u1, hsum_u2]
    norm_num
  have hq_diag : ∑ i : Fin n, q i i = 2 := by
    have h1 : ∀ i, q i i = u1 i ^ 2 + u2 i ^ 2 := fun i => by dsimp [q]; ring
    simp_rw [h1, Finset.sum_add_distrib]
    linarith
  have hq_abs : ∑ i : Fin n, ∑ j : Fin n, |q i j| ≤ 4 * (n : ℝ) / 3 :=
    tang_l1_bound u1 u2 hu1_sq hu2_sq hu12
  have hpt : ∀ i j : Fin n,
      (if i = j then 0 else (1 - A i j)) * q i j ≥
        (if i = j then 0 else (q i j - |q i j|) / 2) := by
    intro i j
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ↓reduceIte]
      have hA01 : A i j = 0 ∨ A i j = 1 := by
        simp only [A, SimpleGraph.adjMatrix_apply]
        by_cases h : G.Adj i j <;> simp [h]
      rcases hA01 with h0 | h1
      · rw [h0]; linarith [le_abs_self (q i j), neg_le_abs (q i j)]
      · rw [h1]; linarith [le_abs_self (q i j)]
  have hcomp_sum :
      ∑ i : Fin n, ∑ j : Fin n, (if i = j then 0 else (1 - A i j)) * q i j =
      -2 - ∑ i : Fin n, ∑ j : Fin n, A i j * q i j := by
    have hA_diag : ∀ i, A i i = 0 := by
      intro i
      simp [A, SimpleGraph.adjMatrix_apply]
    have hrew : ∀ i j : Fin n,
        (if i = j then 0 else (1 - A i j)) * q i j =
        q i j - A i j * q i j - (if i = j then q i j else 0) := by
      intro i j
      by_cases hij : i = j
      · subst hij; simp [hA_diag i]
      · simp [hij]; ring
    simp_rw [hrew, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    linarith
  have hmin_sum :
      ∑ i : Fin n, ∑ j : Fin n, (if i = j then 0 else (q i j - |q i j|) / 2) =
      ((∑ i : Fin n, ∑ j : Fin n, q i j) - ∑ i : Fin n, ∑ j : Fin n, |q i j|) / 2 := by
    have hdiag0 : ∀ i : Fin n, (q i i - |q i i|) / 2 = 0 := by
      intro i
      have hnn : 0 ≤ q i i := by dsimp [q]; nlinarith [sq_nonneg (u1 i), sq_nonneg (u2 i)]
      rw [abs_of_nonneg hnn]; ring
    have hrew : ∀ i j : Fin n,
        (if i = j then 0 else (q i j - |q i j|) / 2) = (q i j - |q i j|) / 2 := by
      intro i j
      by_cases hij : i = j
      · subst hij; simp [hdiag0 i]
      · simp [hij]
    simp_rw [hrew, ← Finset.sum_div, Finset.sum_sub_distrib]
  have hineq :
      ∑ i : Fin n, ∑ j : Fin n, (if i = j then 0 else (q i j - |q i j|) / 2) ≤
      ∑ i : Fin n, ∑ j : Fin n, (if i = j then 0 else (1 - A i j)) * q i j :=
    Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hpt i j))
  rw [hcomp_sum, hmin_sum] at hineq
  linarith

private def threeCliquesGraph (m : ℕ) : SimpleGraph (Fin (3 * m)) where
  Adj i j := i ≠ j ∧ i.val / m = j.val / m
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma three_cliques_lambdaThree (m : ℕ) (hm : 1 ≤ m) :
    (m : ℝ) - 1 ≤ NikiforovQ211.lambdaThree (n := 3 * m) (by omega) (threeCliquesGraph m) := by
  classical
  let G : SimpleGraph (Fin (3 * m)) := threeCliquesGraph m
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  let A : Matrix (Fin (3 * m)) (Fin (3 * m)) ℝ := G.adjMatrix ℝ
  have hA : A.IsHermitian := G.isHermitian_adjMatrix ℝ
  let e : Fin (Fintype.card (Fin (3 * m))) ≃ Fin (3 * m) :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (3 * m))))
  have hcard : 3 ≤ Fintype.card (Fin (3 * m)) := by
    rw [Fintype.card_fin]; omega
  let k0 : Fin (Fintype.card (Fin (3 * m))) := ⟨0, by omega⟩
  let k1 : Fin (Fintype.card (Fin (3 * m))) := ⟨1, by omega⟩
  let k2 : Fin (Fintype.card (Fin (3 * m))) := ⟨2, by omega⟩
  have hlam : NikiforovQ211.lambdaThree (n := 3 * m) (by omega) G = hA.eigenvalues₀ k2 := by
    unfold NikiforovQ211.lambdaThree
    congr 1
  change (m : ℝ) - 1 ≤ NikiforovQ211.lambdaThree (n := 3 * m) (by omega) G
  rw [hlam]
  by_contra hlt
  push Not at hlt
  have hlt_all : ∀ k : Fin (Fintype.card (Fin (3 * m))), 2 ≤ k.val →
      hA.eigenvalues₀ k < (m : ℝ) - 1 := by
    intro k hk
    have hle : hA.eigenvalues₀ k ≤ hA.eigenvalues₀ k2 :=
      hA.eigenvalues₀_antitone (show k2 ≤ k by exact hk)
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  let s : ℝ := Real.sqrt (m : ℝ)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hm_pos
  have hs_sq : s ^ 2 = (m : ℝ) := Real.sq_sqrt (le_of_lt hm_pos)
  let w : Fin 3 → Fin (3 * m) → ℝ := fun c i => if i.val / m = c.val then 1 / s else 0
  have hblock_card : ∀ c : Fin 3,
      (Finset.univ.filter (fun i : Fin (3 * m) => i.val / m = c.val)).card = m := by
    intro c
    have hbij : Finset.univ.filter (fun i : Fin (3 * m) => i.val / m = c.val) =
        Finset.image (fun j : Fin m => (⟨c.val * m + j.val, by
          have hc := c.isLt; have hj := j.isLt; nlinarith⟩ : Fin (3 * m))) Finset.univ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hi
        refine ⟨⟨i.val % m, Nat.mod_lt _ (by omega)⟩, ?_⟩
        ext
        simp only
        have hdiv := Nat.div_add_mod i.val m
        rw [hi] at hdiv
        linarith
      · rintro ⟨j, rfl⟩
        simp only
        rw [Nat.mul_comm c.val m, Nat.mul_add_div (by omega), Nat.div_eq_of_lt j.isLt, add_zero]
    rw [hbij, Finset.card_image_of_injective]
    · simp
    · intro j1 j2 h
      have hval : c.val * m + j1.val = c.val * m + j2.val := congrArg Fin.val h
      exact Fin.ext (by omega)
  have hw_orth : ∀ c d : Fin 3, ∑ i : Fin (3 * m), w c i * w d i = if c = d then 1 else 0 := by
    intro c d
    by_cases hcd : c = d
    · subst hcd
      have h1 : ∀ i : Fin (3 * m), w c i * w c i = if i.val / m = c.val then (1 / s) ^ 2 else 0 := by
        intro i; dsimp [w]; split_ifs <;> ring
      simp_rw [h1, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        hblock_card c]
      simp only [↓reduceIte]
      field_simp [ne_of_gt hs_pos]
      linarith
    · simp only [hcd, ↓reduceIte]
      refine Finset.sum_eq_zero (fun i _ => ?_)
      dsimp [w]
      split_ifs with h1 h2
      · exfalso; exact hcd (Fin.ext (by omega))
      · ring
      · ring
      · ring
  have hAw : ∀ c : Fin 3, A.mulVec (w c) = ((m : ℝ) - 1) • w c := by
    intro c
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    by_cases hi : i.val / m = c.val
    · have hterm : ∀ j : Fin (3 * m), A i j * w c j =
          if j.val / m = c.val ∧ j ≠ i then 1 / s else 0 := by
        intro j
        simp only [A, SimpleGraph.adjMatrix_apply, w]
        by_cases hj : j.val / m = c.val
        · by_cases hji : j = i
          · subst hji; simp [G, threeCliquesGraph, hj]
          · have hadj : G.Adj i j := ⟨Ne.symm hji, by rw [hi, hj]⟩
            simp [hadj, hj, hji]
        · have hnadj : ¬ G.Adj i j := fun h => hj (by rw [← h.2, hi])
          simp [hnadj, hj]
      simp_rw [hterm]
      have hfilt : (Finset.univ.filter (fun j : Fin (3 * m) => j.val / m = c.val ∧ j ≠ i)).card =
          m - 1 := by
        have hsub : Finset.univ.filter (fun j : Fin (3 * m) => j.val / m = c.val ∧ j ≠ i) =
            (Finset.univ.filter (fun j : Fin (3 * m) => j.val / m = c.val)).erase i := by
          ext j; simp [and_comm]
        rw [hsub, Finset.card_erase_of_mem (by simp [hi]), hblock_card c]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, hfilt, nsmul_eq_mul]
      simp only [w, hi, ↓reduceIte]
      rw [Nat.cast_sub hm, Nat.cast_one]
    · have hterm : ∀ j : Fin (3 * m), A i j * w c j = 0 := by
        intro j
        simp only [A, SimpleGraph.adjMatrix_apply, w]
        by_cases hj : j.val / m = c.val
        · have hnadj : ¬ G.Adj i j := fun h => hi (by rw [h.2, hj])
          simp [hnadj]
        · simp [hj]
      simp_rw [hterm, Finset.sum_const_zero]
      simp [w, hi]
  let b := hA.eigenvectorBasis
  let coeff : Fin 3 → Fin (Fintype.card (Fin (3 * m))) → ℝ :=
    fun c k => ∑ i : Fin (3 * m), w c i * (b (e k)).ofLp i
  have hcoeff_zero : ∀ c : Fin 3, ∀ k : Fin (Fintype.card (Fin (3 * m))),
      2 ≤ k.val → coeff c k = 0 := by
    intro c k hk
    have hspec : A.mulVec (b (e k)).ofLp = hA.eigenvalues₀ k • (b (e k)).ofLp := by
      have hev : hA.eigenvalues (e k) = hA.eigenvalues₀ k := by
        unfold Matrix.IsHermitian.eigenvalues; simp [e]
      rw [← hev]
      exact hA.mulVec_eigenvectorBasis (e k)
    have hsymm : A.transpose = A := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact hA
    have hleft : ∑ i : Fin (3 * m), (A.mulVec (w c)) i * (b (e k)).ofLp i =
        ((m : ℝ) - 1) * coeff c k := by
      rw [hAw c]
      simp only [Pi.smul_apply, smul_eq_mul, coeff, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => by ring)
    have hright : ∑ i : Fin (3 * m), (A.mulVec (w c)) i * (b (e k)).ofLp i =
        hA.eigenvalues₀ k * coeff c k := by
      have h1 : ∑ i : Fin (3 * m), (A.mulVec (w c)) i * (b (e k)).ofLp i =
          ∑ j : Fin (3 * m), w c j * (A.mulVec (b (e k)).ofLp) j := by
        simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
        have hij : A i j = A j i := by
          have := congrFun (congrFun hsymm j) i
          simpa [Matrix.transpose_apply] using this
        rw [hij]; ring
      rw [h1, hspec]
      simp only [Pi.smul_apply, smul_eq_mul, coeff, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => by ring)
    have hne : hA.eigenvalues₀ k ≠ (m : ℝ) - 1 := ne_of_lt (hlt_all k hk)
    have hzero : (hA.eigenvalues₀ k - ((m : ℝ) - 1)) * coeff c k = 0 := by linarith
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hne)
  have hparseval : ∀ c d : Fin 3,
      coeff c k0 * coeff d k0 + coeff c k1 * coeff d k1 = if c = d then 1 else 0 := by
    intro c d
    let wc : EuclideanSpace ℝ (Fin (3 * m)) := WithLp.toLp 2 (w c)
    let wd : EuclideanSpace ℝ (Fin (3 * m)) := WithLp.toLp 2 (w d)
    have hrep : inner ℝ (b.repr wc) (b.repr wd) = inner ℝ wc wd := b.repr.inner_map_map wc wd
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct] at hrep
    simp only [star_trivial, dotProduct, OrthonormalBasis.repr_apply_apply] at hrep
    have hinner_cd : ∑ i : Fin (3 * m), wd.ofLp i * wc.ofLp i = if c = d then 1 else 0 := by
      have := hw_orth c d
      simpa [wc, wd, mul_comm] using this
    have hsum_all :
        ∑ k : Fin (Fintype.card (Fin (3 * m))), coeff c k * coeff d k = if c = d then 1 else 0 := by
      have he_sum :
          ∑ k : Fin (Fintype.card (Fin (3 * m))), coeff c k * coeff d k =
          ∑ x : Fin (3 * m), inner ℝ (b x) wd * inner ℝ (b x) wc := by
        rw [← Equiv.sum_comp e]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
        simp only [star_trivial, dotProduct, wc, wd, coeff]
        rw [mul_comm]
      rw [he_sum]
      linarith [hrep, hinner_cd]
    rw [← hsum_all]
    have hpair : ∑ k : Fin (Fintype.card (Fin (3 * m))), coeff c k * coeff d k =
        ∑ k ∈ ({k0, k1} : Finset (Fin (Fintype.card (Fin (3 * m))))), coeff c k * coeff d k := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) (fun k _ hk => ?_)
      have hk2 : 2 ≤ k.val := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        have hne0 : k.val ≠ 0 := fun h => hk.1 (Fin.ext h)
        have hne1 : k.val ≠ 1 := fun h => hk.2 (Fin.ext h)
        omega
      rw [hcoeff_zero c k hk2, zero_mul]
    rw [hpair, Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp [k0, k1] at this)]
  have h00 := hparseval 0 0
  have h11 := hparseval 1 1
  have h22 := hparseval 2 2
  have h01 := hparseval 0 1
  have h02 := hparseval 0 2
  have h12 := hparseval 1 2
  simp only [↓reduceIte, show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 2 by decide] at h00 h11 h22 h01 h02 h12
  set x0 := coeff 0 k0; set y0 := coeff 0 k1
  set x1 := coeff 1 k0; set y1 := coeff 1 k1
  set x2 := coeff 2 k0; set y2 := coeff 2 k1
  have hdet : (x0 * y1 - y0 * x1) ^ 2 = 1 := by
    calc (x0 * y1 - y0 * x1) ^ 2
        = (x0 * x0 + y0 * y0) * (x1 * x1 + y1 * y1) - (x0 * x1 + y0 * y1) ^ 2 := by ring
      _ = 1 * 1 - 0 ^ 2 := by rw [h00, h11, h01]
      _ = 1 := by norm_num
  have hx2 : (x0 * y1 - y0 * x1) * x2 = 0 := by
    calc (x0 * y1 - y0 * x1) * x2
        = y1 * (x0 * x2 + y0 * y2) - y0 * (x1 * x2 + y1 * y2) := by ring
      _ = y1 * 0 - y0 * 0 := by rw [h02, h12]
      _ = 0 := by ring
  have hy2 : (x0 * y1 - y0 * x1) * y2 = 0 := by
    calc (x0 * y1 - y0 * x1) * y2
        = x0 * (x1 * x2 + y1 * y2) - x1 * (x0 * x2 + y0 * y2) := by ring
      _ = x0 * 0 - x1 * 0 := by rw [h02, h12]
      _ = 0 := by ring
  have hdet_ne : x0 * y1 - y0 * x1 ≠ 0 := by intro h; rw [h] at hdet; norm_num at hdet
  have hx20 : x2 = 0 := (mul_eq_zero.mp hx2).resolve_left hdet_ne
  have hy20 : y2 = 0 := (mul_eq_zero.mp hy2).resolve_left hdet_ne
  rw [hx20, hy20] at h22
  norm_num at h22

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  have hne : NikiforovQ211.normalizedValues.Nonempty := by
    refine ⟨NikiforovQ211.lambdaThree (n := 3) (le_refl 3) ⊥ / (3 : ℝ), 3, le_refl 3, ⊥, rfl⟩
  have hub : ∀ x ∈ NikiforovQ211.normalizedValues, x ≤ (1 : ℝ) / 3 := by
    rintro x ⟨n, hn, G, rfl⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hle := lambdaThree_le_third_sub_one hn G
    rw [div_le_iff₀ hn_pos]
    linarith
  have hbdd : BddAbove NikiforovQ211.normalizedValues := ⟨(1 : ℝ) / 3, hub⟩
  apply le_antisymm
  · exact csSup_le hne hub
  · by_contra hlt
    push Not at hlt
    set s := sSup NikiforovQ211.normalizedValues
    have hgap : 0 < (1 : ℝ) / 3 - s := by linarith
    obtain ⟨m, hm_gt⟩ := exists_nat_gt (1 / (3 * ((1 : ℝ) / 3 - s)))
    have hm1 : 1 ≤ m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      rw [hm0, Nat.cast_zero] at hm_gt
      have : (0 : ℝ) < 1 / (3 * ((1 : ℝ) / 3 - s)) := by positivity
      linarith
    let G : SimpleGraph (Fin (3 * m)) := threeCliquesGraph m
    have hmem : NikiforovQ211.lambdaThree (n := 3 * m) (by omega) G / ((3 * m : ℕ) : ℝ) ∈
        NikiforovQ211.normalizedValues := ⟨3 * m, by omega, G, rfl⟩
    have hle_s : NikiforovQ211.lambdaThree (n := 3 * m) (by omega) G / ((3 * m : ℕ) : ℝ) ≤ s :=
      le_csSup hbdd hmem
    have hlow := three_cliques_lambdaThree m hm1
    have h3m_pos : (0 : ℝ) < ((3 * m : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < 3 * m by omega)
    have h1 : ((m : ℝ) - 1) / ((3 * m : ℕ) : ℝ) ≤ s := by
      have : ((m : ℝ) - 1) / ((3 * m : ℕ) : ℝ) ≤
          NikiforovQ211.lambdaThree (n := 3 * m) (by omega) G / ((3 * m : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right hlow (le_of_lt h3m_pos)
      linarith
    have hcast : ((3 * m : ℕ) : ℝ) = 3 * (m : ℝ) := by push_cast; ring
    rw [hcast, div_le_iff₀ (by positivity)] at h1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have h2 : 1 < 3 * (m : ℝ) * ((1 : ℝ) / 3 - s) := by
      have := (div_lt_iff₀ (show (0 : ℝ) < 3 * ((1 : ℝ) / 3 - s) by positivity)).mp hm_gt
      linarith
    linarith
