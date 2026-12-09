import AlmostSpecG2.Entropy

/-! # Theorem E, the counting lemma without polynomial loss

In an entropy minimal language `Y` of entropy `h`, the words of length `n` starting with a fixed
word `β` number `G_n`, and `∑_i G_{iN} e^{-h iN} / (iN) = ∞`. -/

set_option linter.unusedSectionVars false

namespace AlmostSpecG2

open Classical

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma geom_partial {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (n : ℕ) :
    ∑ i ∈ Finset.range n, r ^ i ≤ (1 - r)⁻¹ := by
  rw [← tsum_geometric_of_lt_one h0 h1]
  exact (summable_geometric_of_lt_one h0 h1).sum_le_tsum _ (fun i _ => pow_nonneg h0 i)

/-- A convolution inequality forces divergence of `∑ a_j / j`. -/
lemma conv_harmonic (a : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {c : ℝ} (hc : 0 < c) (n1 : ℕ)
    (hb : ∀ n, n1 ≤ n → c ≤ ∑ m ∈ Finset.range (n + 1), r ^ m * a (n - m)) :
    ∀ M : ℝ, ∃ J, M ≤ ∑ j ∈ Finset.range J, a (j + 1) / (j + 1) := by
  intro M
  by_contra hcon
  push Not at hcon
  set d : ℕ → ℝ := fun j => a (j + 1) / (j + 1) with hd
  have hd0 : ∀ j, 0 ≤ d j := fun j => div_nonneg (ha _) (by positivity)
  set T : ℕ → ℝ := fun n => (∑ m ∈ Finset.range (n + 2), r ^ m * a (n + 1 - m)) / (n + 1)
  -- upper bound
  have hup : ∀ J, ∑ n ∈ Finset.range J, T n ≤ (1 - r)⁻¹ * a 0 + (1 - r)⁻¹ * M := by
    intro J
    have hterm : ∀ n, T n ≤ ∑ m ∈ Finset.range (n + 1), r ^ m * d (n - m) + r ^ n * a 0 := by
      intro n
      simp only [T]
      rw [Finset.sum_range_succ, show n + 1 - (n + 1) = 0 by omega, add_div]
      gcongr
      · rw [Finset.sum_div]
        refine Finset.sum_le_sum (fun m hm => ?_)
        have hm' : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        simp only [hd]
        rw [mul_div_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hr0 _)
        rw [show n + 1 - m = n - m + 1 by omega]
        refine div_le_div_of_nonneg_left (ha _) (by positivity) ?_
        have : ((n - m : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n m
        linarith
      · rw [div_le_iff₀ (by positivity)]
        have : r ^ (n + 1) ≤ r ^ n := pow_le_pow_of_le_one hr0 hr1.le (by omega)
        have h1 : 0 ≤ a 0 := ha 0
        have h2 : r ^ (n + 1) * a 0 ≤ r ^ n * a 0 := mul_le_mul_of_nonneg_right this h1
        have h3 : r ^ n * a 0 ≤ r ^ n * a 0 * ((n : ℝ) + 1) :=
          le_mul_of_one_le_right (mul_nonneg (pow_nonneg hr0 n) h1)
            (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
        linarith
    calc ∑ n ∈ Finset.range J, T n
        ≤ ∑ n ∈ Finset.range J, (∑ m ∈ Finset.range (n + 1), r ^ m * d (n - m) + r ^ n * a 0) :=
          Finset.sum_le_sum (fun n _ => hterm n)
      _ = ∑ m ∈ Finset.range J, ∑ k ∈ Finset.range (J - m), r ^ m * d k +
            (∑ n ∈ Finset.range J, r ^ n) * a 0 := by
          rw [Finset.sum_add_distrib, Finset.sum_mul]
          congr 1
          exact Finset.sum_range_diag_flip J (fun m k => r ^ m * d k)
      _ ≤ ∑ m ∈ Finset.range J, r ^ m * M + (1 - r)⁻¹ * a 0 := by
          gcongr with m hm
          · rw [← Finset.mul_sum]
            refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hr0 _)
            calc ∑ k ∈ Finset.range (J - m), d k ≤ ∑ k ∈ Finset.range J, d k :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le J m))
                    (fun k _ _ => hd0 k)
              _ ≤ M := (hcon J).le
          · exact ha 0
          · exact geom_partial hr0 hr1 J
      _ ≤ (1 - r)⁻¹ * M + (1 - r)⁻¹ * a 0 := by
          rw [← Finset.sum_mul]
          have hM : 0 ≤ M := le_trans (by
            simp only [Finset.range_zero, Finset.sum_empty]; exact le_refl 0) (hcon 0).le
          gcongr
          exact geom_partial hr0 hr1 J
      _ = _ := by ring
  -- lower bound
  have hT0 : ∀ n, 0 ≤ T n := fun n =>
    div_nonneg (Finset.sum_nonneg (fun m _ => mul_nonneg (pow_nonneg hr0 _) (ha _))) (by positivity)
  have hlow : ∀ J, c * ∑ n ∈ Finset.range J, (1 / ((n : ℝ) + 1)) - c * n1 ≤
      ∑ n ∈ Finset.range J, T n := by
    intro J
    have : ∀ n ∈ Finset.range J, c * (1 / ((n : ℝ) + 1)) - (if n < n1 then c else 0) ≤ T n := by
      intro n _
      split_ifs with hn
      · have : c * (1 / ((n : ℝ) + 1)) ≤ c := by
          rw [mul_one_div]; exact div_le_self hc.le (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
        linarith [hT0 n]
      · have h1 := hb (n + 1) (by omega)
        simp only [T, sub_zero]
        rw [mul_one_div]
        exact div_le_div_of_nonneg_right (by push_cast at h1 ⊢; exact h1) (by positivity)
    have h2 := Finset.sum_le_sum this
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h2
    have h3 : ∑ n ∈ Finset.range J, (if n < n1 then c else 0) ≤ c * n1 := by
      calc ∑ n ∈ Finset.range J, (if n < n1 then c else 0)
          ≤ ∑ n ∈ Finset.range n1, c := by
            rw [← Finset.sum_filter]
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hc.le)
            intro n hn; simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢; exact hn.2
        _ = c * n1 := by simp [mul_comm]
    linarith
  have ht := Real.tendsto_sum_range_one_div_nat_succ_atTop
  obtain ⟨J, hJ⟩ := (ht.eventually (Filter.eventually_gt_atTop
    (((1 - r)⁻¹ * a 0 + (1 - r)⁻¹ * M + c * n1) / c))).exists
  rw [div_lt_iff₀ hc] at hJ
  have := (hlow J).trans (hup J)
  linarith

/-- Pass from `∑ a_j / j` to the multiples of `N`, using `a_j ≤ e^{hN} a_{iN}` for
`j ≤ iN < j + N` (monotonicity of `G`). -/
lemma to_multiples (G : ℕ → ℝ) (hG0 : ∀ j, 0 ≤ G j) (hGm : ∀ j, G j ≤ G (j + 1)) {h : ℝ}
    (hh : 0 ≤ h) {N : ℕ} (hN : 1 ≤ N) (J : ℕ) :
    ∑ j ∈ Finset.range J, G (j + 1) * Real.exp (-(h * (j + 1 : ℕ))) / (j + 1) ≤
      (N * N * Real.exp (h * N)) * ∑ i ∈ Finset.range J,
        G ((i + 1) * N) * Real.exp (-(h * ((i + 1) * N : ℕ))) / ((i + 1) * N : ℕ) := by
  set b : ℕ → ℝ := fun i => G ((i + 1) * N) * Real.exp (-(h * ((i + 1) * N : ℕ))) /
    ((i + 1) * N : ℕ)
  have hb0 : ∀ i, 0 ≤ b i := fun i => div_nonneg (mul_nonneg (hG0 _) (Real.exp_pos _).le)
    (Nat.cast_nonneg _)
  have hGmono : ∀ i j, i ≤ j → G i ≤ G j := fun i j hij => by
    induction j, hij using Nat.le_induction with
    | base => exact le_refl _
    | succ j _ ih => exact ih.trans (hGm j)
  have hpt : ∀ j, G (j + 1) * Real.exp (-(h * (j + 1 : ℕ))) / (j + 1) ≤
      (N * Real.exp (h * N)) * b (j / N) := by
    intro j
    set i := j / N
    have hi1 : j + 1 ≤ (i + 1) * N := by
      have := Nat.lt_div_mul_add (a := j) (b := N) (by omega); simp only [i]; nlinarith
    have hi2 : (i + 1) * N ≤ j + N := by
      have := Nat.div_mul_le_self j N; simp only [i]; nlinarith
    have hpos : (0 : ℝ) < ((i + 1) * N : ℕ) := by
      have : 1 ≤ (i + 1) * N := by nlinarith
      exact_mod_cast this
    simp only [b]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (j : ℝ) + 1)]
    have hG : G (j + 1) ≤ G ((i + 1) * N) := hGmono _ _ hi1
    have he : Real.exp (-(h * (j + 1 : ℕ))) ≤
        Real.exp (h * N) * Real.exp (-(h * ((i + 1) * N : ℕ))) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      have : (((i + 1) * N : ℕ) : ℝ) ≤ (j + 1 : ℕ) + N := by
        have : (i + 1) * N ≤ j + 1 + N := by omega
        exact_mod_cast this
      nlinarith
    have hfrac : (((i + 1) * N : ℕ) : ℝ) ≤ N * ((j : ℝ) + 1) := by
      have : (i + 1) * N ≤ N * (j + 1) := by nlinarith
      exact_mod_cast this
    calc G (j + 1) * Real.exp (-(h * (j + 1 : ℕ)))
        ≤ G ((i + 1) * N) * (Real.exp (h * N) * Real.exp (-(h * ((i + 1) * N : ℕ)))) :=
          mul_le_mul hG he (Real.exp_pos _).le (hG0 _)
      _ = (Real.exp (h * N) * (G ((i + 1) * N) * Real.exp (-(h * ((i + 1) * N : ℕ))) /
            ((i + 1) * N : ℕ))) * ((i + 1) * N : ℕ) := by
          field_simp
      _ ≤ (Real.exp (h * N) * (G ((i + 1) * N) * Real.exp (-(h * ((i + 1) * N : ℕ))) /
            ((i + 1) * N : ℕ))) * (N * ((j : ℝ) + 1)) := by
          gcongr
          exact mul_nonneg (Real.exp_pos _).le
            (div_nonneg (mul_nonneg (hG0 _) (Real.exp_pos _).le) hpos.le)
      _ = _ := by ring
  calc ∑ j ∈ Finset.range J, G (j + 1) * Real.exp (-(h * (j + 1 : ℕ))) / (j + 1)
      ≤ ∑ j ∈ Finset.range J, (N * Real.exp (h * N)) * b (j / N) :=
        Finset.sum_le_sum (fun j _ => hpt j)
    _ = (N * Real.exp (h * N)) * ∑ j ∈ Finset.range J, b (j / N) := by rw [Finset.mul_sum]
    _ ≤ (N * Real.exp (h * N)) * (N * ∑ i ∈ Finset.range J, b i) := by
        gcongr
        have hmaps : ∀ j ∈ Finset.range J, j / N ∈ Finset.range J := by
          intro j hj; simp only [Finset.mem_range] at hj ⊢
          exact lt_of_le_of_lt (Nat.div_le_self j N) hj
        rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
        refine Finset.sum_le_sum (fun i _ => ?_)
        rw [Finset.sum_congr rfl (fun j hj => by rw [(Finset.mem_filter.mp hj).2])]
        rw [Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (hb0 i)
        have : ((Finset.range J).filter (fun j => j / N = i)).card ≤ N := by
          calc ((Finset.range J).filter (fun j => j / N = i)).card
              ≤ (Finset.Ico (i * N) (i * N + N)).card := by
                apply Finset.card_le_card
                intro j hj
                simp only [Finset.mem_filter, Finset.mem_Ico] at hj ⊢
                constructor
                · rw [← hj.2]; exact Nat.div_mul_le_self j N
                · have := Nat.lt_div_mul_add (a := j) (b := N) (by omega); rw [hj.2] at this
                  linarith
            _ = N := by simp
        exact_mod_cast this
    _ = _ := by ring

/-- Words of `Y` starting with `β`. -/
def SW (Y : Set (List α)) (β : List α) : Set (List α) := {y | y ∈ Y ∧ β <+: y}

lemma count_SW_mono {Y : Set (List α)} (hY : IsLang Y) (β : List α) (j : ℕ) :
    count (SW Y β) j ≤ count (SW Y β) (j + 1) := by
  have hext : ∀ w ∈ Y, ∃ a : α, w ++ [a] ∈ Y := hY.2.2
  let f : List α → List α := fun w => if h : w ∈ Y then w ++ [Classical.choose (hext w h)] else w
  have hf : ∀ w (h : w ∈ Y), f w = w ++ [Classical.choose (hext w h)] := fun w h => by
    simp only [f, dif_pos h]
  unfold count
  refine Set.ncard_le_ncard_of_injOn f ?_ ?_ (level_finite _ _)
  · intro w hw
    rw [hf w hw.1.1]
    refine ⟨⟨Classical.choose_spec (hext w hw.1.1), hw.1.2.trans (List.prefix_append _ _)⟩, ?_⟩
    simp [hw.2]
  · intro w hw w' hw' heq
    rw [hf w hw.1.1, hf w' hw'.1.1] at heq
    exact (List.append_inj heq (by rw [hw.2, hw'.2])).1

lemma decomp_count {Y : Set (List α)} (hY : IsLang Y) {β : List α} (hβne : β ≠ []) (n : ℕ) :
    count Y n ≤ count (freeOf Y β) n +
      ∑ m ∈ Finset.range (n + 1), count (freeOf Y β) m * count (SW Y β) (n - m) := by
  simp only [count_eq_card]
  set W : Set (List α) → ℕ → Finset (List α) := fun L k => (wordsOfLen k).filter (· ∈ L)
  have hsub : W Y n ⊆ W (freeOf Y β) n ∪ (Finset.range (n + 1)).biUnion
      (fun m => (W (freeOf Y β) m ×ˢ W (SW Y β) (n - m)).image (fun p => p.1 ++ p.2)) := by
    intro w hw
    simp only [W, Finset.mem_filter, mem_wordsOfLen] at hw
    by_cases hb : β <:+: w
    · apply Finset.mem_union_right
      have hex : ∃ m, ∃ a b, w = a ++ β ++ b ∧ a.length = m := by
        obtain ⟨a, b, h⟩ := hb; exact ⟨_, a, b, h.symm, rfl⟩
      obtain ⟨a, b, hab, ham⟩ := Nat.find_spec hex
      have hwY := hw.2
      rw [hab] at hwY
      have hlen : (a ++ β ++ b).length = n := by rw [← hab]; exact hw.1
      simp only [List.length_append] at hlen
      have hβl : 1 ≤ β.length := List.length_pos_iff.mpr hβne
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_product, W,
        Finset.mem_filter, mem_wordsOfLen]
      refine ⟨a.length, by omega, (a, β ++ b), ⟨⟨rfl, hY.factorial.left (v := β ++ b)
        (by simpa [List.append_assoc] using hwY), fun hin => ?_⟩, ⟨by simp; omega,
        hY.factorial.right (u := a) (by simpa [List.append_assoc] using hwY),
        List.prefix_append _ _⟩⟩, by simp [hab, List.append_assoc]⟩
      obtain ⟨a1, a2, h⟩ := hin
      simp only at h
      have := Nat.find_min' hex ⟨a1, a2 ++ β ++ b, by rw [hab, ← h]; simp [List.append_assoc], rfl⟩
      have := congrArg List.length h
      simp at this; omega
    · apply Finset.mem_union_left
      simp only [W, Finset.mem_filter, mem_wordsOfLen]
      exact ⟨hw.1, hw.2, hb⟩
  calc (W Y n).card ≤ _ := Finset.card_le_card hsub
    _ ≤ (W (freeOf Y β) n).card + ((Finset.range (n + 1)).biUnion
      (fun m => (W (freeOf Y β) m ×ˢ W (SW Y β) (n - m)).image (fun p => p.1 ++ p.2))).card :=
        Finset.card_union_le _ _
    _ ≤ _ := by
        gcongr
        refine Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun m _ => ?_))
        exact Finset.card_image_le.trans (by rw [Finset.card_product])

section Blocks
variable [MeasurableSpace α] [MeasurableSingletonClass α]

/-- **Counting lemma.** In an entropy minimal language, `∑_i G_{iN} e^{-h iN}/(iN)` diverges. -/
theorem harmonic_blocks (heb : CP_entbigger α) {Y : Set (List α)} (hY : IsLang Y) (h0 : [] ∈ Y)
    (hmin : EntropyMinimal Y) {β : List α} (hβ : β ∈ Y) (hβne : β ≠ []) {N : ℕ} (hN : 1 ≤ N) :
    ∀ M : ℝ, ∃ t, M ≤ ∑ i ∈ Finset.range t, (count (SW Y β) ((i + 1) * N) : ℝ) *
      Real.exp (-(htop Y * ((i + 1) * N : ℕ))) / ((i + 1) * N : ℕ) := by
  set h := htop Y with hh
  have hh0 : 0 ≤ h := htop_nonneg Y
  obtain ⟨K0, ε, hε, hK0⟩ := free_bound heb hY hmin hβ
  set K := max K0 1
  have hK : ∀ n : ℕ, (count (freeOf Y β) n : ℝ) ≤ K * Real.exp (n * (h - ε)) := fun n =>
    (hK0 n).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have hKpos : 0 < K := lt_of_lt_of_le one_pos (le_max_right _ _)
  set r := Real.exp (-ε)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  set G : ℕ → ℝ := fun j => (count (SW Y β) j : ℝ)
  set a : ℕ → ℝ := fun j => G j * Real.exp (-(h * j))
  have ha : ∀ j, 0 ≤ a j := fun j => mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le
  -- the convolution inequality
  have hconv : ∀ n : ℕ, 1 ≤ K * r ^ n + K * ∑ m ∈ Finset.range (n + 1), r ^ m * a (n - m) := by
    intro n
    have h1 := exp_le_count Y (hY.count_pos h0 n)
    rw [← hh] at h1
    have h2 : (count Y n : ℝ) ≤ K * Real.exp (n * (h - ε)) +
        ∑ m ∈ Finset.range (n + 1), K * Real.exp (m * (h - ε)) * G (n - m) := by
      have := decomp_count hY hβne n
      have h3 : (count Y n : ℝ) ≤ (count (freeOf Y β) n : ℝ) +
          ∑ m ∈ Finset.range (n + 1), (count (freeOf Y β) m : ℝ) * G (n - m) := by
        simp only [G]; exact_mod_cast this
      refine h3.trans (add_le_add (hK n) (Finset.sum_le_sum (fun m _ => ?_)))
      exact mul_le_mul_of_nonneg_right (hK m) (Nat.cast_nonneg _)
    have h4 := h1.trans h2
    have hen : 0 < Real.exp (n * h) := Real.exp_pos _
    have e1 : K * Real.exp (n * (h - ε)) = Real.exp (n * h) * (K * r ^ n) := by
      simp only [r]; rw [← Real.exp_natCast_mul]; rw [mul_left_comm, ← Real.exp_add]; ring_nf
    have e2 : ∀ m ∈ Finset.range (n + 1), K * Real.exp (m * (h - ε)) * G (n - m) =
        Real.exp (n * h) * (K * (r ^ m * a (n - m))) := by
      intro m hm
      have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      simp only [r, a]
      rw [← Real.exp_natCast_mul]
      have : Real.exp (m * (h - ε)) = Real.exp (n * h) * (Real.exp (m * -ε) *
          Real.exp (-(h * ((n - m : ℕ) : ℝ)))) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; push_cast [hmn]; ring
      rw [this]; ring
    rw [e1, Finset.sum_congr rfl e2, ← Finset.mul_sum, ← mul_add] at h4
    have := le_of_mul_le_mul_left (a := Real.exp (n * h)) (b := 1)
      (c := K * r ^ n + ∑ m ∈ Finset.range (n + 1), K * (r ^ m * a (n - m)))
      (by rw [mul_one]; exact h4) hen
    rw [Finset.mul_sum]; exact this
  obtain ⟨n1, hn1⟩ := Filter.eventually_atTop.mp
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).eventually
      (gt_mem_nhds (show (0 : ℝ) < 1 / (2 * K) by positivity)))
  have hb : ∀ n, n1 ≤ n → 1 / (2 * K) ≤ ∑ m ∈ Finset.range (n + 1), r ^ m * a (n - m) := by
    intro n hn
    have h1 := hconv n
    have h2 := hn1 n hn
    have h3 : K * r ^ n < 1 / 2 := by
      have := mul_lt_mul_of_pos_left h2 hKpos; field_simp at this ⊢; linarith
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hdiv := conv_harmonic a ha hr0 hr1 (by positivity) n1 hb
  intro M
  have hC : (0 : ℝ) < N * N * Real.exp (h * N) := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    positivity
  obtain ⟨J, hJ⟩ := hdiv (M * (N * N * Real.exp (h * N)))
  refine ⟨J, ?_⟩
  have hm := to_multiples G (fun j => Nat.cast_nonneg _)
    (fun j => by simp only [G]; exact_mod_cast count_SW_mono hY β j) hh0 hN J
  have : M * (N * N * Real.exp (h * N)) ≤ (N * N * Real.exp (h * N)) *
      ∑ i ∈ Finset.range J, G ((i + 1) * N) * Real.exp (-(h * ((i + 1) * N : ℕ))) /
        ((i + 1) * N : ℕ) := hJ.trans hm
  rw [mul_comm] at this
  exact le_of_mul_le_mul_left this hC

end Blocks

end AlmostSpecG2
