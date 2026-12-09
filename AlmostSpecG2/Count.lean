import AlmostSpecG2.Glue

/-! # Theorem E, counting part: injectivity of the glued words and the weighted count -/

set_option linter.unusedSectionVars false

namespace AlmostSpecG2

open Classical

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma infix_long {l1 l2 r1 r2 g : List α} (h : l1 ++ (g ++ r1) = l2 ++ r2)
    (hlen : l1.length + g.length ≤ l2.length) : ∃ M, l2 = l1 ++ g ++ M := by
  rcases List.append_eq_append_iff.mp h with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
  · rcases List.append_eq_append_iff.mp h2 with ⟨a'', h3, h4⟩ | ⟨c'', h3, h4⟩
    · exact ⟨a'', by rw [h1, h3, List.append_assoc]⟩
    · have : a'.length = l2.length - l1.length := by rw [h1]; simp
      have hc : c''.length = 0 := by
        have := congrArg List.length h3; simp at this; omega
      rw [List.length_eq_zero_iff] at hc; subst hc
      exact ⟨[], by rw [h1, h3]; simp⟩
  · have := congrArg List.length h1; simp at this
    have hg : g.length = 0 := by omega
    have hc : c'.length = 0 := by omega
    rw [List.length_eq_zero_iff] at hg hc; subst hg hc
    exact ⟨[], by simpa using h1.symm⟩

section Inject
variable {Y : Set (List α)} {o β : List α} {τ N : ℕ} {F : Set (List α)}

lemma shift_absurd (hY : Factorial Y) (ho : o ∉ Y) (hN : 1 ≤ N) (hτN : τ ≤ N)
    (hF : ∀ y ∈ F, y ∈ Y ∧ β <+: y ∧ N ∣ y.length)
    {y y' : List α} (hy : y ∈ F) (hy' : y' ∈ F) {p p' : List α × List α}
    (hp : Good o β τ y p) (hp' : Good o β τ y' p') (hlt : y.length < y'.length)
    {ys : List (List α)} {out : List (List α × List α)} (hout : List.Forall₂ (Good o β τ) ys out)
    {R' : List α} (heq : p.2 ++ flat out = p'.2 ++ R') : False := by
  have hgap : y.length + N ≤ y'.length := by
    obtain ⟨a, ha⟩ := (hF y hy).2.2
    obtain ⟨b, hb⟩ := (hF y' hy').2.2
    rw [ha, hb] at hlt ⊢
    have : a < b := by
      by_contra h; push Not at h; have := Nat.mul_le_mul_left N h; omega
    nlinarith
  obtain ⟨-, -, hl, hh, -⟩ := hp
  obtain ⟨-, -, hl', hh', -⟩ := hp'
  cases hout with
  | nil =>
    have := congrArg List.length heq
    simp [flat] at this; omega
  | @cons y2 q ys2 out2 hq _ =>
    obtain ⟨hq1, hq3, -⟩ := hq
    have heq' : p.2 ++ (q.1 ++ (q.2 ++ flat out2)) = p'.2 ++ R' := by
      rw [← heq]; simp [flat, List.append_assoc]
    obtain ⟨M, hM⟩ := infix_long heq' (by omega)
    have hc : HasCopies o 3 p'.2 := by
      rw [hM]; exact (hq3.append M).prepend p.2 |>.mono (le_refl _) |> fun h => by
        simpa [List.append_assoc] using h
    have := copies_le_ham hY ho 3 y' p'.2 (hF y' hy').1 hl' hc
    omega

/-- **Injectivity.** The glued word determines the input blocks. -/
theorem inject (hY : Factorial Y) (ho : o ∉ Y) (hN : 1 ≤ N) (hτN : τ ≤ N)
    (hF : ∀ y ∈ F, y ∈ Y ∧ β <+: y ∧ N ∣ y.length)
    (hsep : ∀ y ∈ F, ∀ y' ∈ F, y.length = y'.length → y ≠ y' → 3 ≤ ham y y') :
    ∀ {ys : List (List α)} {out : List (List α × List α)}, List.Forall₂ (Good o β τ) ys out →
    ∀ {ys' : List (List α)} {out' : List (List α × List α)}, List.Forall₂ (Good o β τ) ys' out' →
      (∀ y ∈ ys, y ∈ F) → (∀ y ∈ ys', y ∈ F) → ys.length = ys'.length → flat out = flat out' →
      ys = ys' := by
  intro ys out h
  induction h with
  | nil =>
    intro ys' out' _ _ _ hlen _
    exact (List.length_eq_zero_iff.mp hlen.symm).symm
  | @cons y p ys out hp hrest ih =>
    intro ys' out' h' hF1 hF2 hlen hfl
    cases h' with
    | nil => simp at hlen
    | @cons y' p' ys'' out'' hp' hrest' =>
      have hy : y ∈ F := hF1 y (by simp)
      have hy' : y' ∈ F := hF2 y' (by simp)
      have hfl' : p.1 ++ (p.2 ++ flat out) = p'.1 ++ (p'.2 ++ flat out'') := by
        simpa [flat, List.append_assoc] using hfl
      obtain ⟨h1, h2⟩ := List.append_inj hfl' (by rw [hp.1, hp'.1])
      rcases lt_trichotomy y.length y'.length with hlt | heq | hgt
      · exact (shift_absurd hY ho hN hτN hF hy hy' hp hp' hlt hrest h2).elim
      · obtain ⟨h3, h4⟩ := List.append_inj h2 (by rw [hp.2.2.1, hp'.2.2.1, heq])
        have hyy : y = y' := by
          by_contra hne
          have h3sep := hsep y hy y' hy' heq hne
          obtain ⟨b1, rfl⟩ := (hF y hy).2.1
          obtain ⟨b2, rfl⟩ := (hF y' hy').2.1
          have hb : b1.length = b2.length := by simpa using heq
          rw [ham_append _ _ rfl, ham_self] at h3sep
          have e1 := hp.2.2.2.2
          have e2 := hp'.2.2.2.2
          simp only [List.drop_left] at e1 e2
          rw [h3] at e1
          have hl1 : (p'.2.drop β.length).length = b1.length := by
            simp [hp'.2.2.1]; omega
          have := ham_triangle (u := b1) (v := p'.2.drop β.length) (w := b2) hl1.symm
            (by rw [hl1, hb])
          rw [ham_comm (p'.2.drop β.length) b2] at this
          omega
        subst hyy
        congr 1
        exact ih hrest' (fun z hz => hF1 z (List.mem_cons_of_mem _ hz))
          (fun z hz => hF2 z (List.mem_cons_of_mem _ hz)) (by simpa using hlen) h4
      · exact (shift_absurd hY ho hN hτN hF hy' hy hp' hp hgt hrest' h2.symm).elim

end Inject

lemma flat_length {o β : List α} {τ : ℕ} : ∀ {ys : List (List α)} {out : List (List α × List α)},
    List.Forall₂ (Good o β τ) ys out → (flat out).length = (ys.map (fun y => τ + y.length)).sum
  | _, _, List.Forall₂.nil => by simp [flat]
  | _, _, List.Forall₂.cons hp t => by
    have := flat_length t
    simp only [flat, List.map_cons, List.flatten_cons, List.length_append, List.sum_cons] at this ⊢
    rw [this, hp.1, hp.2.2.1]

/-- **Weighted count.** If every sequence of blocks from `F` glues, injectively, then
`θ^k ≤ ∑_{n ≤ kΛ} #L_n e^{-hn}` with `θ = ∑_{y∈F} e^{-h(τ+|y|)}`. -/
theorem weighted_count {L : Set (List α)} {o β : List α} {τ : ℕ} (F : Finset (List α)) (h : ℝ)
    (hglue : ∀ ys : List (List α), (∀ y ∈ ys, y ∈ F) →
      ∃ out, List.Forall₂ (Good o β τ) ys out ∧ flat out ∈ L)
    (hinj : ∀ {ys : List (List α)} {out : List (List α × List α)},
      List.Forall₂ (Good o β τ) ys out →
      ∀ {ys' : List (List α)} {out' : List (List α × List α)},
      List.Forall₂ (Good o β τ) ys' out' →
      (∀ y ∈ ys, y ∈ F) → (∀ y ∈ ys', y ∈ F) → ys.length = ys'.length → flat out = flat out' →
      ys = ys')
    {Λ : ℕ} (hΛ : ∀ y ∈ F, τ + y.length ≤ Λ) (k : ℕ) :
    (∑ y ∈ F, Real.exp (-(h * (τ + y.length)))) ^ k ≤
      ∑ n ∈ Finset.range (k * Λ + 1), (count L n : ℝ) * Real.exp (-(h * n)) := by
  have hch : ∀ f : Fin k → List α, ∃ out : List (List α × List α), (∀ j, f j ∈ F) →
      (List.Forall₂ (Good o β τ) (List.ofFn f) out ∧ flat out ∈ L) := by
    intro f
    by_cases hf : ∀ j, f j ∈ F
    · obtain ⟨out, h1, h2⟩ := hglue (List.ofFn f) (by
        intro y hy; obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy; exact hf j)
      exact ⟨out, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨[], fun h => absurd h hf⟩
  choose O hO using hch
  set I := Fintype.piFinset (fun _ : Fin k => F)
  set Φ : (Fin k → List α) → List α := fun f => flat (O f)
  have hI : ∀ f ∈ I, ∀ j, f j ∈ F := fun f hf j => Fintype.mem_piFinset.mp hf j
  have hlen : ∀ f ∈ I, (Φ f).length = ∑ j, (τ + (f j).length) := by
    intro f hf
    rw [flat_length (hO f (hI f hf)).1, List.map_ofFn, List.sum_ofFn]; rfl
  have hinjOn : Set.InjOn Φ I := by
    intro f hf f' hf' heq
    have := hinj (hO f (hI f hf)).1 (hO f' (hI f' hf')).1
      (by intro y hy; obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy; exact hI f hf j)
      (by intro y hy; obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy; exact hI f' hf' j)
      (by simp) heq
    exact List.ofFn_injective this
  have step1 : (∑ y ∈ F, Real.exp (-(h * (τ + y.length)))) ^ k =
      ∑ f ∈ I, ∏ j, Real.exp (-(h * (τ + (f j).length))) := by
    rw [← Finset.prod_univ_sum (fun _ : Fin k => F) (fun _ y => Real.exp (-(h * (τ + y.length))))]
    simp
  have step2 : ∀ f ∈ I, ∏ j, Real.exp (-(h * (τ + (f j).length))) =
      Real.exp (-(h * (Φ f).length)) := by
    intro f hf
    rw [← Real.exp_sum, hlen f hf]
    congr 1
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  rw [step1, Finset.sum_congr rfl step2,
    ← Finset.sum_image (f := fun x : List α => Real.exp (-(h * x.length))) hinjOn]
  have hmaps : ∀ x ∈ I.image Φ, x.length ∈ Finset.range (k * Λ + 1) := by
    intro x hx
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_range, hlen f hf, Nat.lt_succ_iff]
    calc ∑ j, (τ + (f j).length) ≤ ∑ _j : Fin k, Λ := Finset.sum_le_sum (fun j _ => hΛ _ (hI f hf j))
      _ = k * Λ := by simp
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_le_sum (fun n _ => ?_)
  have hc : ((I.image Φ).filter (fun x => x.length = n)).card ≤ count L n := by
    unfold count
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard ?_ (level_finite L n)
    intro x hx
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_image] at hx
    obtain ⟨⟨f, hf, rfl⟩, hxn⟩ := hx
    exact ⟨(hO f (hI f hf)).2, hxn⟩
  calc ∑ x ∈ (I.image Φ).filter (fun x => x.length = n), Real.exp (-(h * x.length))
      = ((I.image Φ).filter (fun x => x.length = n)).card * Real.exp (-(h * n)) := by
        rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2])]
        simp
    _ ≤ (count L n : ℝ) * Real.exp (-(h * n)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (Real.exp_pos _).le

/-- **The final contradiction.** A language with `θ^k ≤ ∑_{n ≤ kΛ} #L_n e^{-hn}` for all `k`
cannot have `θ ≥ 2` (Fekete: `#L_n` is `e^{n h + o(n)}`). -/
theorem no_big_theta {L : Set (List α)} (hL : IsLang L) (h0 : [] ∈ L) {Λ : ℕ} (hΛ : 1 ≤ Λ)
    {θ : ℝ} (hθ : 2 ≤ θ)
    (hk : ∀ k : ℕ, θ ^ k ≤ ∑ n ∈ Finset.range (k * Λ + 1),
      (count L n : ℝ) * Real.exp (-(htop L * n))) : False := by
  set δ := Real.log (3 / 2) / Λ with hδ
  have hΛr : (0 : ℝ) < Λ := by exact_mod_cast hΛ
  have hδpos : 0 < δ := div_pos (Real.log_pos (by norm_num)) hΛr
  obtain ⟨C, hC, hcount⟩ := count_le_exp_add hL h0 hδpos
  have hbound : ∀ k : ℕ, (4 / 3 : ℝ) ^ k ≤ C * (k * Λ + 1) := by
    intro k
    have h1 : ∀ n ∈ Finset.range (k * Λ + 1), (count L n : ℝ) * Real.exp (-(htop L * n)) ≤
        C * (3 / 2 : ℝ) ^ k := by
      intro n hn
      have hn' : (n : ℝ) ≤ k * Λ := by
        have := Finset.mem_range.mp hn; exact_mod_cast Nat.lt_succ_iff.mp this
      calc (count L n : ℝ) * Real.exp (-(htop L * n))
          ≤ C * Real.exp (n * (htop L + δ)) * Real.exp (-(htop L * n)) :=
            mul_le_mul_of_nonneg_right (hcount n) (Real.exp_pos _).le
        _ = C * Real.exp (n * δ) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
        _ ≤ C * Real.exp (k * Λ * δ) := by
            gcongr
        _ = C * (3 / 2 : ℝ) ^ k := by
            congr 1
            rw [hδ, show (k : ℝ) * Λ * (Real.log (3 / 2) / Λ) = k * Real.log (3 / 2) by
              field_simp]
            rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)]
    have h2 := (hk k).trans (Finset.sum_le_sum h1)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
    have h3 : (2 : ℝ) ^ k ≤ θ ^ k := pow_le_pow_left₀ (by norm_num) hθ k
    have h4 : (2 : ℝ) ^ k = (4 / 3 : ℝ) ^ k * (3 / 2 : ℝ) ^ k := by
      rw [← mul_pow]; norm_num
    have h5 : (0 : ℝ) < (3 / 2 : ℝ) ^ k := by positivity
    push_cast at h2
    nlinarith
  -- (4/3)^k grows faster than any linear function
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 4 / 3)
  have ht2 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4)
    (by norm_num : (3 / 4 : ℝ) < 1)
  have hev1 := ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (4 * C * Λ) by positivity))
  have hev2 := ht2.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (4 * C) by positivity))
  obtain ⟨k, hk1, hk2⟩ := (hev1.and hev2).exists
  have hpos : (0 : ℝ) < (4 / 3 : ℝ) ^ k := by positivity
  simp only [pow_one] at hk1
  rw [div_lt_iff₀ hpos] at hk1
  have h34 : (3 / 4 : ℝ) ^ k * (4 / 3 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
  have hb := hbound k
  have : C * (k * Λ + 1) < (4 / 3 : ℝ) ^ k := by
    have e1 : C * (k * Λ) < (4 / 3 : ℝ) ^ k / 4 := by
      have := mul_lt_mul_of_pos_left hk1 (show (0:ℝ) < C * Λ by positivity)
      field_simp at this ⊢; nlinarith
    have e2 : C < (4 / 3 : ℝ) ^ k / 4 := by
      have := mul_lt_mul_of_pos_right hk2 (show (0:ℝ) < C * (4 / 3) ^ k by positivity)
      field_simp at this ⊢; nlinarith
    nlinarith
  linarith

end AlmostSpecG2
