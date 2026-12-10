import Det15.ComponentSearch
import Det15.HubEnergy

namespace Det15

open Finset
open scoped Matrix ComplexOrder

private theorem entry_scale_three_injective :
    Function.Injective (fun z : Eisenstein => 3*z) := by
  intro x y h
  have hr := congrArg QuadraticAlgebra.re h
  have hi := congrArg QuadraticAlgebra.im h
  simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_ofNat,
    QuadraticAlgebra.im_ofNat, mul_zero, zero_mul, add_zero] at hr hi
  exact QuadraticAlgebra.ext (by omega) (by omega)

private theorem re_det_map_of_hermitian {n : ℕ} (A : ComponentMatrix n)
    (ha : Aᴴ = A) : ((A.map toComplex).det).re = (A.det.re : ℝ) := by
  have h := congrArg Matrix.det ha
  rw [Matrix.det_conjTranspose] at h
  have hi := congrArg QuadraticAlgebra.im h
  simp only [QuadraticAlgebra.im_star] at hi
  have hi' : A.det.im = 0 := by omega
  have he : A.det = algebraMap ℤ Eisenstein A.det.re := QuadraticAlgebra.ext rfl hi'
  have hmap : (A.map toComplex).det = toComplex A.det := (RingHom.map_det toComplex.toRingHom A).symm
  have hz : toComplex A.det = (A.det.re : ℂ) := by
    have hh := congrArg toComplex he
    rw [AlgHom.commutes] at hh
    exact hh
  rw [hmap, hz]
  simp

private theorem gram_positive_of_competitive (H : Exponents 15) (h : bound ≤ squaredDet H) :
    ((rowGram H).map toComplex).PosDef := by
  have hpsd : ((rowGram H).map toComplex).PosSemidef := by
    rw [complexGram]
    exact Matrix.posSemidef_self_mul_conjTranspose _
  apply hpsd.posDef_iff_det_ne_zero.mpr
  have hmap : ((rowGram H).map toComplex).det = toComplex (rowGram H).det :=
    (RingHom.map_det toComplex.toRingHom (rowGram H)).symm
  rw [hmap, det_rowGram, AlgHom.commutes]
  change (squaredDet H : ℂ) ≠ 0
  have hb : 0 < bound := by decide
  have hne := ne_of_gt (hb.trans_le h)
  exact_mod_cast hne

/-- Extend the determinant of a same-colour principal submatrix to order fifteen
by the principal-minor inequality. -/
theorem gram_component_det_extension {n : ℕ} (H : Exponents 15) (h : bound ≤ squaredDet H)
    (f : Fin n ↪ Fin 15) (A : ComponentMatrix n) (ha : Aᴴ = A)
    (hscale : (rowGram H).submatrix f f = (3 : Eisenstein) • A) :
    squaredDet H ≤ 3^n * (exactDet A).re * 15^(15-n) := by
  let G := (rowGram H).map toComplex
  have hg : G.det.re = (squaredDet H : ℝ) := by
    change (((rowGram H).map toComplex).det).re = _
    have hmap : ((rowGram H).map toComplex).det = toComplex (rowGram H).det :=
      (RingHom.map_det toComplex.toRingHom (rowGram H)).symm
    rw [hmap, det_rowGram, AlgHom.commutes]
    simp
  have hdiag (i : Fin 15) : (G i i).re = 15 := by
    change (toComplex (rowGram H i i)).re = _
    rw [rowGram_diag]
    exact congrArg Complex.re (map_natCast toComplex 15)
  have hs : (G.submatrix f f).det.re = 3^n * (A.det.re : ℝ) := by
    have Hdet := congrArg (fun M : Matrix (Fin n) (Fin n) Eisenstein => (M.map toComplex).det) hscale
    change (G.submatrix f f).det = _ at Hdet
    rw [show (((3 : Eisenstein) • A).map toComplex) = (3 : ℂ) • A.map toComplex by
      apply Matrix.ext
      intro i j
      change toComplex (3 * A i j) = (3 : ℂ) * toComplex (A i j)
      rw [map_mul]
      exact congrArg (fun z => z * toComplex (A i j)) (map_natCast toComplex 3),
      Matrix.det_smul, Fintype.card_fin] at Hdet
    have he : (3 : ℂ)^n = Complex.ofReal ((3 : ℝ)^n) := by
      rw [Complex.ofReal_pow, Complex.ofReal_ofNat]
    have hRe : ((3 : ℂ)^n).re = (3 : ℝ)^n := congrArg Complex.re he
    have hIm : ((3 : ℂ)^n).im = 0 := congrArg Complex.im he
    rw [Hdet, Complex.mul_re, hRe, hIm, zero_mul, sub_zero,
      re_det_map_of_hermitian A ha]
  have hw := det_le_principal_of_const_diag (gram_positive_of_competitive H h) (by norm_num)
    hdiag f.injective
  rw [hg, hs] at hw
  rw [exactDet_eq_det]
  exact_mod_cast hw

private theorem gram_component_det_test_of_extension {n : ℕ} (H : Exponents 15)
    (h : bound < squaredDet H ∨ bound ≤ squaredDet H ∧ n < 15)
    (f : Fin n ↪ Fin 15) (A : ComponentMatrix n) (ha : Aᴴ = A)
    (hscale : (rowGram H).submatrix f f = (3 : Eisenstein) • A) :
    bound * 5^n < (exactDet A).re * 15^15 := by
  have hn : n ≤ 15 := by simpa only [Fintype.card_fin] using
    Fintype.card_le_of_injective f f.injective
  have hw := gram_component_det_extension H (h.elim le_of_lt And.left) f A ha hscale
  have hb : bound < 3^n * (exactDet A).re * 15^(15-n) := by
    rcases h with hlt | ⟨hle, hn'⟩
    · exact hlt.trans_le hw
    · apply lt_of_le_of_ne (hle.trans hw)
      intro he
      have hdiv : (5 : ℤ) ∣ (15 : ℤ)^(15-n) :=
        dvd_pow (by decide) (show 15 - n ≠ 0 by omega)
      exact (show ¬(5 : ℤ) ∣ bound by decide) (he ▸ dvd_mul_of_dvd_right hdiv _)
  have ht := mul_lt_mul_of_pos_right hb (show 0 < (5 : ℤ)^n by positivity)
  have hp : 3^n * (exactDet A).re * 15^(15-n) * 5^n = (exactDet A).re * 15^15 := by
    calc
      _ = (exactDet A).re * (((3 : ℤ)^n * 5^n) * 15^(15-n)) := by ring
      _ = _ := by rw [← mul_pow, show (3 : ℤ) * 5 = 15 by norm_num, ← pow_add,
        Nat.add_sub_of_le hn]
  rwa [hp] at ht

/-- A same-colour principal submatrix of a strict improvement passes the
normalized determinant threshold, at every order. -/
theorem gram_component_det_test {n : ℕ} (H : Exponents 15) (h : bound < squaredDet H)
    (f : Fin n ↪ Fin 15) (A : ComponentMatrix n) (ha : Aᴴ = A)
    (hscale : (rowGram H).submatrix f f = (3 : Eisenstein) • A) :
    bound * 5^n < (exactDet A).re * 15^15 :=
  gram_component_det_test_of_extension H (Or.inl h) f A ha hscale

/-- For a proper principal submatrix, the Hadamard extension is divisible by
five. The strict cut therefore also retains matrices attaining the bound. -/
theorem gram_component_det_test_inclusive {n : ℕ} (H : Exponents 15) (h : bound ≤ squaredDet H)
    (hn : n < 15) (f : Fin n ↪ Fin 15) (A : ComponentMatrix n) (ha : Aᴴ = A)
    (hscale : (rowGram H).submatrix f f = (3 : Eisenstein) • A) :
    bound * 5^n < (exactDet A).re * 15^15 :=
  gram_component_det_test_of_extension H (Or.inr ⟨h, hn⟩) f A ha hscale

private theorem sum_embedding_le {n m : ℕ} (f : Fin n ↪ Fin m) (s : Finset (Fin n))
    (t : Finset (Fin m)) (g : Fin m → ℤ) (hsub : s.map f ⊆ t) (hg : ∀ i, 0 ≤ g i) :
    ∑ i ∈ s, g (f i) ≤ ∑ i ∈ t, g i := by
  rw [← sum_map]
  exact sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hg i)

theorem ordered_component_weight {n : ℕ} (A : ComponentMatrix n)
    (ha : Aᴴ = A) : (∑ i, ∑ j ∈ univ.erase i, (A i j).norm) = 2 * componentWeight A := by
  let a (i j : Fin n) : ℤ := if i < j then (A i j).norm else 0
  have hsym (i j : Fin n) : (A j i).norm = (A i j).norm := by
    have he : star (A j i) = A i j := congr_fun (congr_fun ha i) j
    rw [← he, QuadraticAlgebra.norm_star]
  have he (i j : Fin n) : (if j ≠ i then (A i j).norm else 0) = a i j + a j i := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [a, h, h.ne', h.not_gt]
    · simp [a]
    · simp [a, h, h.ne, h.not_gt, hsym]
  have hE (i : Fin n) : (∑ j ∈ univ.erase i, (A i j).norm) = ∑ j, (a i j + a j i) := by
    rw [show univ.erase i = univ.filter (· ≠ i) by ext; simp, sum_filter]
    exact sum_congr rfl fun j _ => he i j
  simp_rw [hE, sum_add_distrib]
  rw [sum_comm (f := a)]
  have hwt : componentWeight A = ∑ j, ∑ i, a i j := by simp only [componentWeight, sum_filter, a]
  rw [hwt]
  ring

/-- The energy budget for an embedded component follows by restricting the
ordered off-diagonal sum. -/
theorem gram_component_weight_le {n : ℕ} (H : Exponents 15) (f : Fin n ↪ Fin 15)
    (A : ComponentMatrix n) (ha : Aᴴ = A)
    (hscale : (rowGram H).submatrix f f = (3 : Eisenstein) • A) :
    9 * componentWeight A ≤ energy H := by
  have hentry (i j : Fin n) : (rowGram H (f i) (f j)).norm = 9 * (A i j).norm := by
    have h : rowGram H (f i) (f j) = 3 * A i j := congr_fun (congr_fun hscale i) j
    rw [h, map_mul, show (3 : Eisenstein).norm = 9 by decide]
  have hrow (i : Fin n) : (∑ j ∈ univ.erase i, (rowGram H (f i) (f j)).norm) ≤ rowEnergy H (f i) := by
    apply sum_embedding_le f _ _ _ _ (fun _ => norm_nonneg _)
    intro x hx
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hx
    exact mem_erase.mpr ⟨f.injective.ne (mem_erase.mp hj).1, mem_univ _⟩
  have hh := sum_le_sum (s := univ) (fun i _ => hrow i)
  have hh' : (∑ i, rowEnergy H (f i)) ≤ ∑ j, rowEnergy H j :=
    sum_embedding_le f _ _ _ (subset_univ _) (fun _ => sum_nonneg fun _ _ => norm_nonneg _)
  have hb := hh.trans hh'
  simp_rw [hentry, ← mul_sum, sum_rowEnergy_eq_twiceEnergy, twiceEnergy_eq_two_mul,
    ordered_component_weight A ha] at hb
  linarith

/-- Every principal prefix of an embedded component passes the exact tests. -/
private theorem gram_component_prefix_passes_of_threshold {n : ℕ} (H : Exponents 15)
    (h : bound < squaredDet H ∨ bound ≤ squaredDet H ∧ n < 15)
    (hQ : energy H ≤ 168) (f : Fin n ↪ Fin 15) (A : ComponentMatrix n) (ha : Aᴴ = A)
    (hscale : (rowGram H).submatrix f f = (3 : Eisenstein) • A) : prefixPasses A := by
  induction n with
  | zero => trivial
  | succ n ih =>
    constructor
    · apply decide_eq_true
      exact ⟨by have := gram_component_weight_le H f A ha hscale; omega,
        gram_component_det_test_of_extension H h f A ha hscale⟩
    · let w := Fin.castSuccEmb.trans f
      have hs : (rowGram H).submatrix w w = (3 : Eisenstein) • dropLast A :=
        congrArg dropLast hscale
      have h' : bound < squaredDet H ∨ bound ≤ squaredDet H ∧ n < 15 :=
        h.imp_right (fun ⟨hle, hn⟩ => ⟨hle, by omega⟩)
      exact ih h' w (dropLast A) (congrArg dropLast ha) hs

theorem gram_component_prefix_passes {n : ℕ} (H : Exponents 15) (h : bound < squaredDet H)
    (hQ : energy H ≤ 168) (f : Fin n ↪ Fin 15) (A : ComponentMatrix n) (ha : Aᴴ = A)
    (hscale : (rowGram H).submatrix f f = (3 : Eisenstein) • A) : prefixPasses A :=
  gram_component_prefix_passes_of_threshold H (Or.inl h) hQ f A ha hscale

theorem gram_component_prefix_passes_inclusive {n : ℕ} (H : Exponents 15) (h : bound ≤ squaredDet H)
    (hn : n < 15) (hQ : energy H ≤ 168) (f : Fin n ↪ Fin 15) (A : ComponentMatrix n) (ha : Aᴴ = A)
    (hscale : (rowGram H).submatrix f f = (3 : Eisenstein) • A) : prefixPasses A :=
  gram_component_prefix_passes_of_threshold H (Or.inr ⟨h, hn⟩) hQ f A ha hscale

theorem componentLabels_of_edge_test {n : ℕ} (H : Exponents 15) (h : bound ≤ squaredDet H)
    (f : Fin n ↪ Fin 15) (A : ComponentMatrix n) (hdiag : ∀ i, A i i = 5)
    (hstar : ∀ i j, A j i = star (A i j))
    (hscale : (rowGram H).submatrix f f = (3 : Eisenstein) • A)
    (hcolour : ∀ i j, rowColour H (f i) = rowColour H (f j)) :
    ∀ i j, i < j → A i j ∈ edgeAlphabet := by
  intro i j hij
  by_cases hz : A i j = 0
  · simp [edgeAlphabet, hz]
  have he (i j : Fin n) : rowGram H (f i) (f j) = 3 * A i j :=
    congr_fun (congr_fun hscale i) j
  obtain ⟨z, hzlab, hzscale⟩ := gram_label_mem H (f i) (f j) (hcolour i j) (by
    rw [he]
    intro h0
    apply hz
    apply entry_scale_three_injective
    simpa using h0)
  have hz' : z = A i j := entry_scale_three_injective (hzscale.symm.trans (he i j))
  let g : Fin 2 ↪ Fin n := ⟨![i,j], by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact (hij.ne (show i = j from hab)).elim
    · exact (hij.ne' (show j = i from hab)).elim
    · rfl⟩
  let M : ComponentMatrix 2 := !![5, z; star z, 5]
  have hM : A.submatrix g g = M := by
    apply Matrix.ext
    intro u v
    fin_cases u <;> fin_cases v
    · exact hdiag i
    · exact hz'.symm
    · change A j i = star z
      rw [hz']
      exact hstar i j
    · exact hdiag j
  have hMstar : Mᴴ = M := by
    apply Matrix.ext
    intro a b
    fin_cases a <;> fin_cases b <;> simp [M, Matrix.conjTranspose_apply]
  have hsub : (rowGram H).submatrix (g.trans f) (g.trans f) = (3 : Eisenstein) • M := by
    have hh := congrArg (fun N : ComponentMatrix n => N.submatrix g g) hscale
    change (rowGram H).submatrix (g.trans f) (g.trans f) = (3 : Eisenstein) • (A.submatrix g g) at hh
    rwa [hM] at hh
  have hdet := gram_component_det_test_inclusive H h (by decide) (g.trans f) M hMstar hsub
  rw [exactDet_eq_det, edgeComponent_det] at hdet
  change bound * 25 < (25 - z.norm) * 15^15 at hdet
  have hlarge := (mem_largeDetEdgeLabels z).mpr ⟨hzlab, by rwa [mul_comm 25 bound]⟩
  rw [← hz']
  apply List.mem_cons_of_mem
  apply List.mem_eraseDups.mpr
  exact List.mem_append_left _ hlarge

/-- The support graph of a Hermitian component, with no diagonal edges. -/
def componentSupport {n : ℕ} (A : ComponentMatrix n) (hstar : ∀ i j, A j i = star (A i j)) :
    SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ A i j ≠ 0
  symm := ⟨fun i j h => ⟨h.1.symm, by rw [hstar i j, star_ne_zero]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The majority component budget excludes the energy already used by the spokes. -/
theorem single_minority_component_weight_le {n : ℕ} (H : Exponents 15)
    {h : Fin 15} {c : Phase} (hc : SingleMinority H h c) (f : Fin n ↪ Fin 15)
    (hf : ∀ i, f i ≠ h) (A : ComponentMatrix n) (ha : Aᴴ = A)
    (hscale : (rowGram H).submatrix f f = (3 : Eisenstein) • A) :
    9 * componentWeight A + 42 ≤ energy H := by
  let s := (univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≠ p.2)
  let g (p : Fin 15 × Fin 15) := (rowGram H p.1 p.2).norm
  let p : (Fin n × Fin n) ↪ (Fin 15 × Fin 15) := f.prodMap f
  have hsub : s.map p ⊆ majorityPairs h := by
    intro x hx
    obtain ⟨⟨i,j⟩,hm,rfl⟩ := mem_map.mp hx
    exact mem_majorityPairs.mpr ⟨hf i, hf j, f.injective.ne (mem_filter.mp hm).2⟩
  have hle := sum_le_sum_of_subset_of_nonneg (f := g) hsub (fun _ _ _ => norm_nonneg _)
  rw [sum_map, majority_energy_eq] at hle
  have hentry (i j : Fin n) : g (p (i,j)) = 9 * (A i j).norm := by
    have he : rowGram H (f i) (f j) = 3 * A i j := congr_fun (congr_fun hscale i) j
    change (rowGram H (f i) (f j)).norm = _
    rw [he, map_mul, show (3 : Eisenstein).norm = 9 by decide]
  have hh : (∑ x ∈ s, g (p x)) = ∑ i, ∑ j ∈ univ.erase i, 9 * (A i j).norm := by
    simp only [s, sum_filter]
    rw [show (univ : Finset (Fin n × Fin n)) = univ ×ˢ univ from univ_product_univ.symm]
    rw [sum_product _ _ (fun q => if q.1 ≠ q.2 then g (p q) else 0)]
    apply sum_congr rfl
    intro i _
    rw [show (univ.erase i : Finset (Fin n)) = univ.filter (fun j => i ≠ j) by
      ext j; simp [ne_comm], sum_filter]
    simp_rw [hentry]
  simp only [hh, ← mul_sum, ordered_component_weight A ha] at hle
  have hlo := single_minority_spoke_energy_lower H hc
  omega

/-- If the exact support of a normalized Gram slice is connected, its matrix
appears in the anchored catalogue after a permutation and sixth-root switching. -/
private theorem gram_component_in_catalogue_of_weight {n : ℕ} (H : Exponents 15)
    (h : bound < squaredDet H ∨ bound ≤ squaredDet H ∧ n < 15)
    (hQ : energy H ≤ 168) (b : ℤ)
    (f : Fin n ↪ Fin 15) (A : ComponentMatrix n)
    (hdiag : ∀ i, A i i = 5) (hstar : ∀ i j, A j i = star (A i j))
    (hscale : (rowGram H).submatrix f f = (3 : Eisenstein) • A)
    (hcolour : ∀ i j, rowColour H (f i) = rowColour H (f j))
    (hconn : (componentSupport A hstar).Connected)
    (hweight : ∀ p : Equiv.Perm (Fin n), componentWeight (A.submatrix p p) ≤ b) :
    ∃ (p : Equiv.Perm (Fin n)) (s : Fin n → Eisenstein), (∀ i, s i ∈ sixthRoots) ∧
      switchComponent (A.submatrix p p) s ∈ componentCatalogueWithBudget b n := by
  obtain ⟨p, hp⟩ := exists_connected_order _ hconn
  let w := p.toEmbedding.trans f
  let M := A.submatrix p p
  have hMs : Mᴴ = M := by
    apply Matrix.ext
    intro i j
    change star (A (p j) (p i)) = A (p i) (p j)
    exact (hstar (p j) (p i)).symm
  have hd : ∀ i, M i i = 5 := fun i => hdiag (p i)
  have hs : (rowGram H).submatrix w w = (3 : Eisenstein) • M :=
    congrArg (fun N : ComponentMatrix n => N.submatrix p p) hscale
  have hstar' : ∀ i j, M j i = star (M i j) := fun i j => hstar (p i) (p j)
  obtain ⟨s, hunit, hmem⟩ := componentCatalogueWithBudget_complete_ordered b M hd hstar'
    (componentLabels_of_edge_test H (h.elim le_of_lt And.left) w M hd hstar' hs
      (fun i j => hcolour (p i) (p j)))
    (fun j hj => by
      obtain ⟨i, hij, he⟩ := hp j hj
      exact ⟨i, hij, he.2⟩)
    (gram_component_prefix_passes_of_threshold H h hQ w M hMs hs) (hweight p)
  exact ⟨p, s, hunit, hmem⟩

theorem gram_component_in_budget_catalogue {n : ℕ} (H : Exponents 15) (h : bound < squaredDet H)
    (hQ : energy H ≤ 168) (b : ℤ) (hb : energy H < 9*(b+1))
    (f : Fin n ↪ Fin 15) (A : ComponentMatrix n)
    (hdiag : ∀ i, A i i = 5) (hstar : ∀ i j, A j i = star (A i j))
    (hscale : (rowGram H).submatrix f f = (3 : Eisenstein) • A)
    (hcolour : ∀ i j, rowColour H (f i) = rowColour H (f j))
    (hconn : (componentSupport A hstar).Connected) :
    ∃ (p : Equiv.Perm (Fin n)) (s : Fin n → Eisenstein), (∀ i, s i ∈ sixthRoots) ∧
      switchComponent (A.submatrix p p) s ∈ componentCatalogueWithBudget b n := by
  apply gram_component_in_catalogue_of_weight H (Or.inl h) hQ b f A hdiag hstar hscale hcolour hconn
  intro p
  have ha : (A.submatrix p p)ᴴ = A.submatrix p p := Matrix.ext fun i j => (hstar (p j) (p i)).symm
  have he := gram_component_weight_le H (p.toEmbedding.trans f) _ ha
    (congrArg (fun N : ComponentMatrix n => N.submatrix p p) hscale)
  omega

/-- Proper connected same-colour components of matrices meeting the bound
are covered by the same strict catalogue. -/
theorem gram_component_in_budget_catalogue_inclusive {n : ℕ} (H : Exponents 15)
    (h : bound ≤ squaredDet H) (hn : n < 15)
    (hQ : energy H ≤ 168) (b : ℤ) (hb : energy H < 9*(b+1))
    (f : Fin n ↪ Fin 15) (A : ComponentMatrix n)
    (hdiag : ∀ i, A i i = 5) (hstar : ∀ i j, A j i = star (A i j))
    (hscale : (rowGram H).submatrix f f = (3 : Eisenstein) • A)
    (hcolour : ∀ i j, rowColour H (f i) = rowColour H (f j))
    (hconn : (componentSupport A hstar).Connected) :
    ∃ (p : Equiv.Perm (Fin n)) (s : Fin n → Eisenstein), (∀ i, s i ∈ sixthRoots) ∧
      switchComponent (A.submatrix p p) s ∈ componentCatalogueWithBudget b n := by
  apply gram_component_in_catalogue_of_weight H (Or.inr ⟨h, hn⟩) hQ b f A hdiag hstar hscale
    hcolour hconn
  intro p
  have ha : (A.submatrix p p)ᴴ = A.submatrix p p := Matrix.ext fun i j => (hstar (p j) (p i)).symm
  have he := gram_component_weight_le H (p.toEmbedding.trans f) _ ha
    (congrArg (fun N : ComponentMatrix n => N.submatrix p p) hscale)
  omega

/-- Every connected majority component of a low-energy mixed improvement is
covered by the budget-five search. -/
theorem mixed_component_in_weight_five_catalogue {n : ℕ} (H : Exponents 15)
    (h : bound < squaredDet H) (hQ : energy H < 96) {hub : Fin 15} {c : Phase}
    (hc : SingleMinority H hub c) (f : Fin n ↪ Fin 15) (hf : ∀ i, f i ≠ hub)
    (A : ComponentMatrix n) (hdiag : ∀ i, A i i = 5) (hstar : ∀ i j, A j i = star (A i j))
    (hscale : (rowGram H).submatrix f f = (3 : Eisenstein) • A)
    (hconn : (componentSupport A hstar).Connected) :
    ∃ (p : Equiv.Perm (Fin n)) (s : Fin n → Eisenstein), (∀ i, s i ∈ sixthRoots) ∧
      switchComponent (A.submatrix p p) s ∈ componentCatalogueWithBudget 5 n := by
  apply gram_component_in_catalogue_of_weight H (Or.inl h) (by omega) 5 f A hdiag hstar hscale
    (fun i j => (hc.2 (f i) (hf i)).trans (hc.2 (f j) (hf j)).symm) hconn
  intro p
  have ha : (A.submatrix p p)ᴴ = A.submatrix p p := Matrix.ext fun i j => (hstar (p j) (p i)).symm
  have he := single_minority_component_weight_le H hc (p.toEmbedding.trans f) (fun i => hf (p i)) _ ha
    (congrArg (fun N : ComponentMatrix n => N.submatrix p p) hscale)
  omega

theorem gram_component_in_catalogue {n : ℕ} (H : Exponents 15) (h : bound < squaredDet H)
    (hQ : energy H ≤ 168) (f : Fin n ↪ Fin 15) (A : ComponentMatrix n)
    (hdiag : ∀ i, A i i = 5) (hstar : ∀ i j, A j i = star (A i j))
    (hscale : (rowGram H).submatrix f f = (3 : Eisenstein) • A)
    (hcolour : ∀ i j, rowColour H (f i) = rowColour H (f j))
    (hconn : (componentSupport A hstar).Connected) :
    ∃ (p : Equiv.Perm (Fin n)) (s : Fin n → Eisenstein), (∀ i, s i ∈ sixthRoots) ∧
      switchComponent (A.submatrix p p) s ∈ componentCatalogue n :=
  gram_component_in_budget_catalogue H h hQ 18 (by omega) f A hdiag hstar hscale hcolour hconn

/-- Every same-colour slice has an exact Hermitian normalization of diagonal five. -/
theorem same_colour_component_normalization {n : ℕ} (H : Exponents 15) (f : Fin n ↪ Fin 15)
    (hcolour : ∀ i j, rowColour H (f i) = rowColour H (f j)) :
    ∃ A : ComponentMatrix n, (∀ i, A i i = 5) ∧ (∀ i j, A j i = star (A i j)) ∧
      (rowGram H).submatrix f f = (3 : Eisenstein) • A := by
  classical
  choose A hA using fun i j => (gram_colour_arithmetic H (by decide) (f i) (f j)).1 (hcolour i j)
  refine ⟨A, ?_, ?_, Matrix.ext fun i j => hA i j⟩
  · intro i
    apply entry_scale_three_injective
    change 3 * A i i = 3 * 5
    rw [← hA, rowGram_diag]
    decide
  · intro i j
    apply entry_scale_three_injective
    change 3 * A j i = 3 * star (A i j)
    rw [← hA, ← rowGram_star_apply H (f i) (f j), hA, star_mul]
    have ht : star (3 : Eisenstein) = 3 := by decide
    rw [ht, mul_comm]

/-- A connected same-colour slice of order `n` requires at least `9 (n-1)` energy. -/
theorem gram_component_order_le {n : ℕ} (H : Exponents 15) (f : Fin n ↪ Fin 15)
    (A : ComponentMatrix n) (hstar : ∀ i j, A j i = star (A i j))
    (hscale : (rowGram H).submatrix f f = (3 : Eisenstein) • A)
    (hconn : (componentSupport A hstar).Connected) :
    9 * ((n : ℤ) - 1) ≤ energy H := by
  obtain ⟨p, hp⟩ := exists_connected_order _ hconn
  let M := A.submatrix p p
  have hMs : Mᴴ = M := Matrix.ext fun i j => (hstar (p j) (p i)).symm
  have hs : (rowGram H).submatrix (p.toEmbedding.trans f) (p.toEmbedding.trans f) =
      (3 : Eisenstein) • M := congrArg (fun N : ComponentMatrix n => N.submatrix p p) hscale
  have hweight := gram_component_weight_le H (p.toEmbedding.trans f) M hMs hs
  have horder := component_order_le_weight_add_one M (fun j hj => by
    obtain ⟨i, hij, he⟩ := hp j hj
    exact ⟨i, hij, he.2⟩)
  omega

/-- The weight-five search covers all possible component orders in the
low-energy single-minority case. -/
theorem mixed_component_order_le_six {n : ℕ} (H : Exponents 15) (hQ : energy H < 96)
    {hub : Fin 15} {c : Phase} (hc : SingleMinority H hub c)
    (f : Fin n ↪ Fin 15) (hf : ∀ i, f i ≠ hub) (A : ComponentMatrix n)
    (hstar : ∀ i j, A j i = star (A i j))
    (hscale : (rowGram H).submatrix f f = (3 : Eisenstein) • A)
    (hconn : (componentSupport A hstar).Connected) : n ≤ 6 := by
  obtain ⟨p,hp⟩ := exists_connected_order _ hconn
  let M := A.submatrix p p
  have hM : Mᴴ = M := Matrix.ext fun i j => (hstar (p j) (p i)).symm
  have hweight := single_minority_component_weight_le H hc (p.toEmbedding.trans f)
    (fun i => hf (p i)) M hM (congrArg (fun N : ComponentMatrix n => N.submatrix p p) hscale)
  have horder := component_order_le_weight_add_one M (fun j hj => by
    obtain ⟨i,hij,he⟩ := hp j hj
    exact ⟨i,hij,he.2⟩)
  omega

end Det15
