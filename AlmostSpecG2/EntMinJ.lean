import AlmostSpecG2.Blocks

/-! # Theorem J, core: an irreducible subshift with `J(1,m)` is entropy minimal (counting)

Suppose a proper subshift `Y` has full entropy; by Quas–Trow take `Y` entropy minimal, and pick
`o ∈ L \ Y`. Blocks `κ z̃ δ` (Lemma B) built from the words `b z` of `Y` are concatenated with no
further changes. Since each block has only ONE free change, a 3-separated family of words `z`
is decoded uniquely (the copies of `o` in `δ` locate the block ends); the harmonic divergence
`∑ G_n e^{-nh}/n = ∞` then contradicts `#L_n = e^{nh + o(n)}`. The counting machinery
(`inject`, `weighted_count`, `no_big_theta`, `harmonic_blocks`, `exists_separated`) is the one
used for Theorem E. -/

set_option linter.unusedSectionVars false

namespace AlmostSpecG2

open Classical

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma count_SW_le_add {Y : Set (List α)} (hY : IsLang Y) (b : List α) (n : ℕ) :
    ∀ k, count (SW Y b) n ≤ count (SW Y b) (n + k)
  | 0 => le_refl _
  | k + 1 => (count_SW_le_add hY b n k).trans (count_SW_mono hY b (n + k))

/-- The words `b y` of `Y` of length `n` are counted by their tails `y` of length `n`, split by
a type taking values in a finite set `T`. -/
lemma count_SW_le_fibers {ι : Type*} [DecidableEq ι] {Y : Set (List α)} (hY : IsLang Y)
    (b : List α) (T : Finset ι) (typ : List α → ι) (hT : ∀ z, b ++ z ∈ Y → typ z ∈ T) (n : ℕ) :
    count (SW Y b) n ≤
      ∑ θ ∈ T, ((wordsOfLen n).filter (fun z => b ++ z ∈ Y ∧ typ z = θ)).card := by
  refine (count_SW_le_add hY b n b.length).trans ?_
  rw [count_eq_card]
  have h1 : ((wordsOfLen (n + b.length)).filter (· ∈ SW Y b)).card ≤
      ((wordsOfLen n).filter (fun z => b ++ z ∈ Y)).card := by
    refine Finset.card_le_card_of_injOn (List.drop b.length) ?_ ?_
    · intro y hy
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_wordsOfLen] at hy
      obtain ⟨hlen, hyY, s, rfl⟩ := hy
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_wordsOfLen, List.drop_left]
      simp only [List.length_append] at hlen
      exact ⟨by omega, hyY⟩
    · intro y hy y' hy' he
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_wordsOfLen] at hy hy'
      obtain ⟨-, -, s, rfl⟩ := hy
      obtain ⟨-, -, s', rfl⟩ := hy'
      simp only [List.drop_left] at he
      rw [he]
  refine h1.trans (le_of_eq ?_)
  rw [Finset.card_eq_sum_card_fiberwise (f := typ) (t := T)]
  · congr 1; funext θ; rw [Finset.filter_filter]
  · intro z hz
    have hz' : z ∈ (wordsOfLen n).filter (fun z => b ++ z ∈ Y) := hz
    exact hT z (Finset.mem_filter.mp hz').2

/-- **No proper entropy-minimal subshift of full entropy** under `J(1,m)`. -/
theorem no_fullentropy_J [MeasurableSpace α] [MeasurableSingletonClass α] (heb : CP_entbigger α) {L : Set (List α)} (hL : IsLang L)
    (hirr : Irreducible L) {m : ℕ} (hJ : Junction 1 m L)
    {Y : Set (List α)} (hY : IsLang Y) (h0Y : [] ∈ Y) (hYL : Y ⊆ L) (hYmin : EntropyMinimal Y)
    (hent : htop Y = htop L) {o : List α} (hoL : o ∈ L) (hoY : o ∉ Y) : False := by
  have h0 : [] ∈ L := hYL h0Y
  -- Lemma L, with a nonempty right word (extend by one letter inside `Y`)
  obtain ⟨a, ha, b0, hb0, hN0⟩ := imaxR_spec (L := L) (Y := Y) (r := 1) (s := m) h0 h0Y
  obtain ⟨x, hx⟩ := hY.2.2 b0 hb0
  set b := b0 ++ [x] with hbdef
  have hN : NeedsR L 1 m a b (imaxR L Y 1 m) := hN0.extend hL [x]
  have hbne : b ≠ [] := by simp [b]
  -- Lemma S: markers, from two-word gluing `J(m+1, m+1)`
  obtain ⟨U, V, U', V', hU, hV, -, -, -, hS⟩ :=
    markersJ hL h0 hirr (hJ.mono (a' := m + 1) (b' := m + 1) (by omega) (by omega))
  set τw := U' ++ V' with hτw
  have hcl : ∀ s₁ s₂, s₁ ∈ Gset L U V → s₂ ∈ Gset L U V → s₁ ++ τw ++ s₂ ∈ Gset L U V :=
    fun _ _ h₁ h₂ => G_closure hL hS h₁ h₂
  -- Lemma B: blocks
  obtain ⟨Kb, Db, hblk⟩ := block_lemma hL hirr hJ hYL ha hN hU hV hoL
  have hblk' : ∀ z : List α, ∃ κ z' δ : List α, b ++ z ∈ Y → (κ.length < Kb ∧ δ.length < Db ∧
      z'.length = z.length ∧ ham z z' ≤ 1 ∧ HasCopies o 3 δ ∧ κ ++ z' ++ δ ∈ Gset L U V) := by
    intro z
    by_cases hz : b ++ z ∈ Y
    · obtain ⟨κ, z', δ, h⟩ := hblk z hz; exact ⟨κ, z', δ, fun _ => h⟩
    · exact ⟨[], [], [], fun h => absurd h hz⟩
  choose κf zf δf hB using hblk'
  -- types
  set typ : List α → ℕ × ℕ := fun z => ((κf z).length, (δf z).length) with htyp
  set T : Finset (ℕ × ℕ) := Finset.range Kb ×ˢ Finset.range Db with hTdef
  have hT : ∀ z, b ++ z ∈ Y → typ z ∈ T := by
    intro z hz
    simp only [T, typ, Finset.mem_product, Finset.mem_range]
    exact ⟨(hB z hz).1, (hB z hz).2.1⟩
  have hTne : T.Nonempty := ⟨typ [], hT [] (by simpa [b] using hx)⟩
  set cmax := Kb + Db + τw.length with hcmax
  set N := cmax + 1 with hNdef
  have hN1 : 1 ≤ N := by omega
  have hq : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨x⟩
  set q := Fintype.card α with hqdef
  set h := htop L with hh
  have hh0 : 0 ≤ h := htop_nonneg L
  set M0 : ℝ := 16 * q ^ 2 * Real.exp (h * cmax) with hM0
  obtain ⟨t, ht⟩ := harmonic_blocks heb hY h0Y hYmin hx hbne hN1 (T.card * M0)
  rw [hent] at ht
  set Z : ℕ × ℕ → ℕ → Finset (List α) := fun θ i =>
    (wordsOfLen ((i + 1) * N)).filter (fun z => b ++ z ∈ Y ∧ typ z = θ) with hZ
  -- pigeonhole over the types
  have hsum : ∑ _θ ∈ T, M0 ≤ ∑ θ ∈ T, ∑ i ∈ Finset.range t,
      ((Z θ i).card : ℝ) * Real.exp (-(h * ((i + 1) * N : ℕ))) / ((i + 1) * N : ℕ) := by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_comm]
    refine ht.trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← Finset.sum_div, ← Finset.sum_mul]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
      (by positivity)
    exact_mod_cast count_SW_le_fibers hY b T typ hT ((i + 1) * N)
  obtain ⟨θ0, hθ0T, hθ0⟩ := Finset.exists_le_of_sum_le hTne hsum
  obtain ⟨k0, d0⟩ := θ0
  simp only [T, Finset.mem_product, Finset.mem_range] at hθ0T
  set c := d0 + τw.length + k0 with hc
  have hcN : c ≤ N := by omega
  have hccmax : (c : ℝ) ≤ cmax := by exact_mod_cast (show c ≤ cmax by omega)
  -- 3-separated subsets
  have hS3 : ∀ i, ∃ S ⊆ Z (k0, d0) i, (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 3 ≤ ham x y) ∧
      (Z (k0, d0) i).card ≤ S.card * (4 * q ^ 2 * ((i + 1) * N + 1)) := fun i =>
    exists_separated (Z (k0, d0) i) ((i + 1) * N) (by
      intro w hw; simp only [Z, Finset.mem_filter, mem_wordsOfLen] at hw; exact hw.1) hq
  choose S hSZ hSsep hScard using hS3
  have hSmem : ∀ i, ∀ z ∈ S i, b ++ z ∈ Y ∧ typ z = (k0, d0) ∧ z.length = (i + 1) * N := by
    intro i z hz
    have := hSZ i hz
    simp only [Z, Finset.mem_filter, mem_wordsOfLen] at this
    exact ⟨this.2.1, this.2.2, this.1⟩
  set F := (Finset.range t).biUnion S with hFdef
  have hFmem : ∀ z ∈ F, ∃ i < t, z ∈ S i := by
    intro z hz; simpa [F] using hz
  have hFprop : ∀ z ∈ (F : Set (List α)), z ∈ Y ∧ ([] : List α) <+: z ∧ N ∣ z.length := by
    intro z hz
    obtain ⟨i, -, hi⟩ := hFmem z hz
    obtain ⟨h1, -, h3⟩ := hSmem i z hi
    exact ⟨hY.factorial.right h1, List.nil_prefix, ⟨i + 1, by rw [h3, mul_comm]⟩⟩
  have hFsep : ∀ y ∈ (F : Set (List α)), ∀ y' ∈ (F : Set (List α)), y.length = y'.length →
      y ≠ y' → 3 ≤ ham y y' := by
    intro y hy y' hy' hl hne
    obtain ⟨i, -, hi⟩ := hFmem y hy
    obtain ⟨i', -, hi'⟩ := hFmem y' hy'
    have e1 := (hSmem i y hi).2.2
    have e2 := (hSmem i' y' hi').2.2
    have hii : i = i' := by
      have : (i + 1) * N = (i' + 1) * N := by rw [← e1, ← e2, hl]
      have := Nat.eq_of_mul_eq_mul_right (by omega) this
      omega
    subst hii
    exact hSsep i y hi y' hi' hne
  have hFz : ∀ z ∈ F, (κf z).length = k0 ∧ (δf z).length = d0 ∧
      (zf z).length = z.length ∧ ham z (zf z) ≤ 1 ∧ HasCopies o 3 (δf z) ∧
      κf z ++ zf z ++ δf z ∈ Gset L U V := by
    intro z hz
    obtain ⟨i, -, hi⟩ := hFmem z hz
    obtain ⟨h1, h2, -⟩ := hSmem i z hi
    obtain ⟨-, -, h3, h4, h5, h6⟩ := hB z h1
    simp only [typ, Prod.mk.injEq] at h2
    exact ⟨h2.1, h2.2, h3, h4, h5, h6⟩
  -- θ ≥ 2
  have hθ : 2 ≤ ∑ y ∈ F, Real.exp (-(h * (c + y.length))) := by
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range t)) S := by
      intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro y hyi hyj
      have e1 := (hSmem i y hyi).2.2
      have e2 := (hSmem j y hyj).2.2
      apply hij
      have := Nat.eq_of_mul_eq_mul_right (by omega) (e1.symm.trans e2)
      omega
    rw [Finset.sum_biUnion hdisj]
    have hterm : ∀ i ∈ Finset.range t,
        Real.exp (-(h * c)) / (8 * q ^ 2) * (((Z (k0, d0) i).card : ℝ) *
          Real.exp (-(h * ((i + 1) * N : ℕ))) / ((i + 1) * N : ℕ)) ≤
        ∑ y ∈ S i, Real.exp (-(h * (c + y.length))) := by
      intro i _
      set n := (i + 1) * N
      have hm1 : 1 ≤ n := by simp only [n]; nlinarith
      have hmr : (1 : ℝ) ≤ n := by exact_mod_cast hm1
      rw [Finset.sum_congr rfl (fun y hy => by rw [(hSmem i y hy).2.2]), Finset.sum_const,
        nsmul_eq_mul]
      have hc1 : ((Z (k0, d0) i).card : ℝ) ≤ (S i).card * (8 * q ^ 2 * n) := by
        have h1 := hScard i
        have h2 : ((Z (k0, d0) i).card : ℝ) ≤ (S i).card * (4 * q ^ 2 * (n + 1)) := by
          exact_mod_cast h1
        have h3 : (4 * (q : ℝ) ^ 2 * (n + 1)) ≤ 8 * q ^ 2 * n := by nlinarith [sq_nonneg (q:ℝ)]
        exact h2.trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _))
      have hqr : (0 : ℝ) < q := by exact_mod_cast hq
      have hexp : Real.exp (-(h * ((c : ℝ) + (n : ℝ)))) =
          Real.exp (-(h * c)) * Real.exp (-(h * n)) := by
        rw [← Real.exp_add]; ring_nf
      rw [hexp]
      have hpos1 : 0 < Real.exp (-(h * c)) := Real.exp_pos _
      have hpos2 : 0 < Real.exp (-(h * n)) := Real.exp_pos _
      rw [show Real.exp (-(h * c)) / (8 * q ^ 2) *
          ((Z (k0, d0) i).card * Real.exp (-(h * n)) / n) =
        ((Z (k0, d0) i).card / (8 * q ^ 2 * n)) * (Real.exp (-(h * c)) * Real.exp (-(h * n))) by
          field_simp]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [div_le_iff₀ (by positivity)]
      exact hc1
    have hsum2 := Finset.sum_le_sum hterm
    rw [← Finset.mul_sum] at hsum2
    have hpos : 0 ≤ Real.exp (-(h * c)) / (8 * q ^ 2) := by positivity
    have := mul_le_mul_of_nonneg_left hθ0 hpos
    have hqr : (0 : ℝ) < q := by exact_mod_cast hq
    have heq : Real.exp (-(h * c)) / (8 * q ^ 2) * M0 = 2 * Real.exp (h * (cmax - c)) := by
      rw [hM0, show Real.exp (-(h * c)) / (8 * q ^ 2) * (16 * q ^ 2 * Real.exp (h * cmax)) =
        2 * (Real.exp (-(h * c)) * Real.exp (h * cmax)) by field_simp; ring]
      rw [← Real.exp_add]; ring_nf
    have hge : 2 ≤ 2 * Real.exp (h * (cmax - c)) := by
      have : 1 ≤ Real.exp (h * (cmax - c)) :=
        Real.one_le_exp (mul_nonneg hh0 (by linarith))
      linarith
    linarith
  -- a first block
  have hFne : F.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro hF0
    rw [hF0, Finset.sum_empty] at hθ
    norm_num at hθ
  obtain ⟨z0, hz0⟩ := hFne
  obtain ⟨-, hd0, -, -, hc0, hs0⟩ := hFz z0 hz0
  -- gluing
  have hglue : ∀ zs : List (List α), (∀ z ∈ zs, z ∈ F) →
      ∃ out, List.Forall₂ (Good o [] c) zs out ∧ flat out ∈ L := by
    intro zs hzs
    refine ⟨gOut τw κf zf δf (δf z0) zs, ?_, ?_⟩
    · exact gOut_good τw κf zf δf zs (fun z hz => by
        obtain ⟨h1, h2, h3, h4, h5, -⟩ := hFz z (hzs z hz); exact ⟨h1, h2, h3, h4, h5⟩)
        (δf z0) hd0 hc0
    · have hm := gW_mem τw κf zf δf hcl zs _ hs0 (fun z hz => (hFz z (hzs z hz)).2.2.2.2.2)
      have e := gW_eq τw κf zf δf (δf z0) zs
      have hm' : (κf z0 ++ zf z0) ++ (flat (gOut τw κf zf δf (δf z0) zs)) ++
          gLast δf (δf z0) zs ∈ L := by
        rw [List.append_assoc, ← e]; simpa [List.append_assoc] using hm.1
      exact hL.factorial.mid hm'
  have hinj := @inject α _ _ Y o [] c N (F : Set (List α)) hY.factorial hoY hN1 hcN
    hFprop hFsep
  set Λ := c + t * N + 1
  have hΛ : ∀ y ∈ F, c + y.length ≤ Λ := by
    intro y hy
    obtain ⟨i, hi, hiy⟩ := hFmem y hy
    rw [(hSmem i y hiy).2.2]
    have : (i + 1) * N ≤ t * N := Nat.mul_le_mul_right _ (by omega)
    omega
  have hwc := weighted_count (L := L) F h hglue
    (fun h1 _ _ h2 h3 h4 h5 h6 => hinj h1 h2 (fun y hy => by simpa using h3 y hy)
      (fun y hy => by simpa using h4 y hy) h5 h6) hΛ
  exact no_big_theta hL h0 (Λ := Λ) (by omega) hθ (fun k => hwc k)

/-- **Theorem J, core (`J(1,m)`).** An irreducible subshift with `J(1,m)` is entropy minimal.
Inputs: Quas–Trow (a full-entropy entropy-minimal subshift), Climenhaga–Pavlov entbigger. -/
theorem entMin_J1 [MeasurableSpace α] [MeasurableSingletonClass α]
    (hqt : QuasTrow_EntMinSub α) (heb : CP_entbigger α)
    {L : Set (List α)} (hL : IsLang L) (hirr : Irreducible L) {m : ℕ} (hJ : Junction 1 m L) :
    EntropyMinimal L := by
  intro L' hL' h0' hsub hne
  by_contra hge
  push Not at hge
  obtain ⟨Y, hY, h0Y, hYL', hYent, hYmin⟩ := hqt L' hL' h0'
  have hYL := hYL'.trans hsub
  have hent : htop Y = htop L := le_antisymm (htop_mono hYL) (hYent ▸ hge)
  obtain ⟨o, hoL, hoY⟩ : ∃ o ∈ L, o ∉ Y := by
    by_contra h
    push Not at h
    exact hne (Set.Subset.antisymm hsub (fun w hw => hYL' (h w hw)))
  exact no_fullentropy_J heb hL hirr hJ hY h0Y hYL hYmin hent hoL hoY

end AlmostSpecG2
