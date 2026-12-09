import AlmostSpecG2.Words

/-! # Word-count entropy: basic facts, Fekete, cores, and the gap for `β`-free words -/

set_option linter.unusedSectionVars false

namespace AlmostSpecG2

open Real

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma htop_bdd (L : Set (List α)) :
    BddBelow (Set.range fun n : ℕ => Real.log (count L (n + 1)) / (n + 1)) :=
  ⟨0, by rintro _ ⟨n, rfl⟩; exact div_nonneg (Real.log_natCast_nonneg _) (by positivity)⟩

lemma htop_nonneg (L : Set (List α)) : 0 ≤ htop L :=
  le_ciInf fun n => div_nonneg (Real.log_natCast_nonneg _) (by positivity)

lemma htop_le (L : Set (List α)) {n : ℕ} (hn : 1 ≤ n) :
    htop L ≤ Real.log (count L n) / n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have := ciInf_le (htop_bdd L) k
  unfold htop; push_cast; exact this

lemma exp_le_count (L : Set (List α)) {n : ℕ} (hpos : 0 < count L n) :
    Real.exp (n * htop L) ≤ count L n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [CharP.cast_eq_zero, zero_mul, Real.exp_zero, Nat.one_le_cast]; exact hpos
  · have h1 := htop_le L hn
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn
    have : (n : ℝ) * htop L ≤ Real.log (count L n) := by
      rw [le_div_iff₀ hnr] at h1; linarith
    calc Real.exp (n * htop L) ≤ Real.exp (Real.log (count L n)) := Real.exp_le_exp.mpr this
      _ = count L n := Real.exp_log (by exact_mod_cast hpos)

lemma htop_mono {L L' : Set (List α)} (h : L' ⊆ L) : htop L' ≤ htop L := by
  refine ciInf_mono (htop_bdd L') fun n => ?_
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rcases Nat.eq_zero_or_pos (count L' (n + 1)) with h0 | hpos
  · rw [h0]; simp only [CharP.cast_eq_zero, Real.log_zero]; exact Real.log_natCast_nonneg _
  · exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast count_mono h _)

lemma count_zero_le_one (D : Set (List α)) : count D 0 ≤ 1 := by
  unfold count
  calc (level D 0).ncard ≤ ({[]} : Set (List α)).ncard :=
        Set.ncard_le_ncard (fun w hw => by simpa [List.length_eq_zero_iff] using hw.2)
          (Set.finite_singleton _)
    _ = 1 := Set.ncard_singleton _

lemma count_mul_le_pow {D : Set (List α)} (hD : Factorial D) (n0 : ℕ) :
    ∀ q : ℕ, count D (q * n0) ≤ count D n0 ^ q := by
  intro q
  induction q with
  | zero => simpa using count_zero_le_one D
  | succ q ih =>
    calc count D ((q + 1) * n0) = count D (q * n0 + n0) := by ring_nf
      _ ≤ count D (q * n0) * count D n0 := count_add_le hD _ _
      _ ≤ count D n0 ^ q * count D n0 := Nat.mul_le_mul_right _ ih
      _ = count D n0 ^ (q + 1) := by ring

/-- From one good level, a geometric bound at every level (factorial sets). -/
lemma count_le_of_one_level {D : Set (List α)} (hD : Factorial D) {n0 : ℕ} (hn0 : 1 ≤ n0)
    {s : ℝ} (h : (count D n0 : ℝ) ≤ Real.exp (n0 * s)) :
    ∀ n : ℕ, (count D n : ℝ) ≤
      (((Fintype.card α : ℝ) + 1) ^ n0 * Real.exp (n0 * |s|)) * Real.exp (n * s) := by
  intro n
  set q := n / n0
  set r := n % n0
  have hn : n = q * n0 + r := by rw [Nat.div_add_mod' n n0]
  have hr : r < n0 := Nat.mod_lt _ (by omega)
  have h1 : count D n ≤ count D n0 ^ q * count D r := by
    rw [hn]
    exact (count_add_le hD _ _).trans (Nat.mul_le_mul_right _ (count_mul_le_pow hD n0 q))
  have h2 : (count D r : ℝ) ≤ ((Fintype.card α : ℝ) + 1) ^ n0 := by
    have := count_le_pow D r
    calc (count D r : ℝ) ≤ (Fintype.card α : ℝ) ^ r := by exact_mod_cast this
      _ ≤ ((Fintype.card α : ℝ) + 1) ^ r := pow_le_pow_left₀ (by positivity) (by linarith) r
      _ ≤ ((Fintype.card α : ℝ) + 1) ^ n0 :=
          pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg (Fintype.card α) : (0:ℝ) ≤ _)]) hr.le
  have h3 : (count D n0 : ℝ) ^ q ≤ Real.exp (q * n0 * s) := by
    calc (count D n0 : ℝ) ^ q ≤ Real.exp (n0 * s) ^ q :=
          pow_le_pow_left₀ (by positivity) h q
      _ = Real.exp (q * n0 * s) := by rw [← Real.exp_natCast_mul]; ring_nf
  have h4 : Real.exp (q * n0 * s) ≤ Real.exp (n0 * |s|) * Real.exp (n * s) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have : (n : ℝ) = q * n0 + r := by exact_mod_cast hn
    rw [this]
    have hrs : -(r * s) ≤ n0 * |s| := by
      have : (r : ℝ) ≤ n0 := by exact_mod_cast hr.le
      have h5 : -(r * s) ≤ r * |s| := by
        have := neg_abs_le s
        nlinarith [Nat.cast_nonneg (α := ℝ) r]
      nlinarith [abs_nonneg s]
    linarith
  calc (count D n : ℝ) ≤ (count D n0 : ℝ) ^ q * count D r := by exact_mod_cast h1
    _ ≤ Real.exp (q * n0 * s) * ((Fintype.card α : ℝ) + 1) ^ n0 :=
        mul_le_mul h3 h2 (by positivity) (by positivity)
    _ ≤ (Real.exp (n0 * |s|) * Real.exp (n * s)) * ((Fintype.card α : ℝ) + 1) ^ n0 :=
        mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = _ := by ring

/-! ### Fekete: subexponential upper bound -/

lemma IsLang.count_pos {L : Set (List α)} (hL : IsLang L) (h0 : [] ∈ L) (n : ℕ) :
    0 < count L n := by
  induction n with
  | zero => rw [count_zero_of_nil h0]; norm_num
  | succ n ih =>
    obtain ⟨w, hw, hwn⟩ : ∃ w, w ∈ L ∧ w.length = n := by
      by_contra hc
      push Not at hc
      have : level L n = ∅ := by
        ext w; simp only [level, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        exact fun h => hc w h.1 h.2
      unfold count at ih; rw [this] at ih; simp at ih
    obtain ⟨a, ha⟩ := hL.2.2 w hw
    exact AlmostSpecG2.count_pos ha (by simp [hwn])

/-- For every `δ > 0`, `#L_n ≤ C e^{n (h + δ)}` (Fekete's lemma). -/
lemma count_le_exp_add {L : Set (List α)} (hL : IsLang L) (h0 : [] ∈ L) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (count L n : ℝ) ≤ C * Real.exp (n * (htop L + δ)) := by
  set u : ℕ → ℝ := fun n => Real.log (count L n)
  have hpos := hL.count_pos h0
  have hsub : Subadditive u := by
    intro m n
    simp only [u]
    rw [← Real.log_mul (by exact_mod_cast (hpos m).ne') (by exact_mod_cast (hpos n).ne')]
    exact Real.log_le_log (by exact_mod_cast hpos _)
      (by exact_mod_cast count_add_le hL.factorial m n)
  have hbdd : BddBelow (Set.range fun n => u n / n) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)⟩
  have hlim : hsub.lim ≤ htop L := by
    refine le_ciInf fun k => ?_
    have := hsub.lim_le_div hbdd (n := k + 1) (by omega)
    simpa [u] using this
  have ht := hsub.tendsto_lim hbdd
  have hev : ∀ᶠ n in Filter.atTop, u n / n < htop L + δ :=
    ht.eventually (gt_mem_nhds (by linarith))
  obtain ⟨n0, hn0⟩ := Filter.eventually_atTop.mp hev
  refine ⟨((Fintype.card α : ℝ) + 1) ^ n0, by positivity, fun n => ?_⟩
  have hh : 0 ≤ htop L + δ := by linarith [htop_nonneg L]
  by_cases hn : n0 ≤ n ∧ 1 ≤ n
  · have h1 := hn0 n hn.1
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn.2
    have : Real.log (count L n) < n * (htop L + δ) := by
      simp only [u] at h1; rw [div_lt_iff₀ hnr] at h1; linarith
    have h2 : (count L n : ℝ) < Real.exp (n * (htop L + δ)) := by
      rw [← Real.exp_log (by exact_mod_cast hpos n : (0:ℝ) < count L n)]
      exact Real.exp_lt_exp.mpr this
    have h3 : (1 : ℝ) ≤ ((Fintype.card α : ℝ) + 1) ^ n0 :=
      one_le_pow₀ (by linarith [(Nat.cast_nonneg (Fintype.card α) : (0:ℝ) ≤ _)])
    nlinarith [Real.exp_pos (n * (htop L + δ))]
  · have hn' : n < n0 ∨ n = 0 := by omega
    have h1 : (count L n : ℝ) ≤ ((Fintype.card α : ℝ) + 1) ^ n0 := by
      calc (count L n : ℝ) ≤ (Fintype.card α : ℝ) ^ n := by exact_mod_cast count_le_pow L n
        _ ≤ ((Fintype.card α : ℝ) + 1) ^ n := pow_le_pow_left₀ (by positivity) (by linarith) n
        _ ≤ ((Fintype.card α : ℝ) + 1) ^ n0 := by
          rcases hn' with h | h
          · exact pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg (Fintype.card α) : (0:ℝ) ≤ _)]) h.le
          · subst h; simp only [pow_zero]
            exact one_le_pow₀ (by linarith [(Nat.cast_nonneg (Fintype.card α) : (0:ℝ) ≤ _)])
    have h2 : (1 : ℝ) ≤ Real.exp (n * (htop L + δ)) := Real.one_le_exp (by positivity)
    nlinarith [(by positivity : (0:ℝ) ≤ ((Fintype.card α : ℝ) + 1) ^ n0)]

/-! ### The core of a factorial set -/

/-- `w` extends by exactly `k` letters on each side inside `D`. -/
def Ext (D : Set (List α)) (w : List α) (k : ℕ) : Prop :=
  ∃ u v : List α, u.length = k ∧ v.length = k ∧ u ++ w ++ v ∈ D

lemma mem_core {D : Set (List α)} {w : List α} : w ∈ core D ↔ ∀ k, Ext D w k := Iff.rfl

lemma ext_of_ge {D : Set (List α)} (hD : Factorial D) {u w v : List α} (h : u ++ w ++ v ∈ D)
    {k : ℕ} (hu : k ≤ u.length) (hv : k ≤ v.length) : Ext D w k := by
  refine ⟨u.drop (u.length - k), v.take k, by simp; omega, by simp; omega, hD _ _ h ?_⟩
  have e1 := List.take_append_drop (u.length - k) u
  have e2 := List.take_append_drop k v
  refine ⟨u.take (u.length - k), v.drop k, ?_⟩
  calc _ = (u.take (u.length - k) ++ u.drop (u.length - k)) ++ w ++
        (v.take k ++ v.drop k) := by simp only [List.append_assoc]
     _ = u ++ w ++ v := by rw [e1, e2]

lemma Ext.mono {D : Set (List α)} (hD : Factorial D) {w : List α} {k j : ℕ} (h : Ext D w k)
    (hjk : j ≤ k) : Ext D w j := by
  obtain ⟨u, v, hu, hv, h⟩ := h
  exact ext_of_ge hD h (by omega) (by omega)

lemma core_subset {D : Set (List α)} : core D ⊆ D := by
  intro w hw
  obtain ⟨u, v, hu, hv, h⟩ := hw 0
  simp only [List.length_eq_zero_iff] at hu hv
  subst hu hv; simpa using h

lemma core_isLang {D : Set (List α)} (hD : Factorial D) : IsLang (core D) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x w hw hx k
    obtain ⟨p, s, rfl⟩ := hx
    obtain ⟨u, v, hu, hv, h⟩ := hw k
    exact ext_of_ge hD (u := u ++ p) (v := s ++ v) (by simpa [List.append_assoc] using h)
      (by simp; omega) (by simp; omega)
  · intro w hw
    have hk : ∀ k, ∃ a : α, Ext D (a :: w) k := by
      intro k
      obtain ⟨u, v, hu, hv, h⟩ := hw (k + 1)
      rcases List.eq_nil_or_concat u with h0 | ⟨u0, a, rfl⟩
      · subst h0; simp at hu
      · refine ⟨a, ext_of_ge hD (u := u0) (v := v) (by simpa [List.append_assoc] using h)
          (by simp at hu; omega) (by omega)⟩
    by_contra hc
    push Not at hc
    have hc' : ∀ a : α, ∃ k, ¬ Ext D (a :: w) k := by
      intro a; by_contra h'; push Not at h'; exact hc a h'
    choose kf hkf using hc'
    obtain ⟨a, ha⟩ := hk (Finset.univ.sup kf)
    exact hkf a (ha.mono hD (Finset.le_sup (Finset.mem_univ a)))
  · intro w hw
    have hk : ∀ k, ∃ a : α, Ext D (w ++ [a]) k := by
      intro k
      obtain ⟨u, v, hu, hv, h⟩ := hw (k + 1)
      cases v with
      | nil => simp at hv
      | cons a v0 =>
        exact ⟨a, ext_of_ge hD (u := u) (v := v0) (by simpa [List.append_assoc] using h)
          (by omega) (by simp at hv; omega)⟩
    by_contra hc
    push Not at hc
    have hc' : ∀ a : α, ∃ k, ¬ Ext D (w ++ [a]) k := by
      intro a; by_contra h'; push Not at h'; exact hc a h'
    choose kf hkf using hc'
    obtain ⟨a, ha⟩ := hk (Finset.univ.sup kf)
    exact hkf a (ha.mono hD (Finset.le_sup (Finset.mem_univ a)))

/-! ### Entropy gap for `β`-free words in an entropy minimal language -/

/-- The words of `L` that do not contain `β`. -/
def freeOf (L : Set (List α)) (β : List α) : Set (List α) := {w | w ∈ L ∧ ¬ β <:+: w}

lemma freeOf_factorial {L : Set (List α)} (hL : Factorial L) (β : List α) :
    Factorial (freeOf L β) := by
  intro x w hw hx
  exact ⟨hL _ _ hw.1 hx, fun hb => hw.2 (hb.trans hx)⟩

section Gap
variable [MeasurableSpace α] [MeasurableSingletonClass α]

/-- In an entropy minimal language, the words avoiding a fixed word `β ∈ L` grow at an
exponential rate strictly below `h(L)`. Uses Climenhaga–Pavlov Lemma entbigger. -/
lemma free_bound (heb : CP_entbigger α) {L : Set (List α)} (hL : IsLang L)
    (hmin : EntropyMinimal L) {β : List α} (hβ : β ∈ L) :
    ∃ K ε : ℝ, 0 < ε ∧ ∀ n : ℕ,
      (count (freeOf L β) n : ℝ) ≤ K * Real.exp (n * (htop L - ε)) := by
  set D := freeOf L β
  have hD : Factorial D := freeOf_factorial hL.factorial β
  obtain ⟨heb1, heb2⟩ := heb D hD
  by_cases hc : [] ∈ core D
  · have hcL : core D ⊆ L := fun w hw => (core_subset hw).1
    have hne : core D ≠ L := by
      intro h
      rw [← h] at hβ
      exact (core_subset hβ).2 (List.infix_refl β)
    have hlt := hmin (core D) (core_isLang hD) hc hcL hne
    rw [← heb1 hc] at hlt
    set ε := (htop L - htop D) / 2 with hε
    have hεpos : 0 < ε := by rw [hε]; linarith
    obtain ⟨n, hn⟩ := exists_lt_of_ciInf_lt (show htop D < htop D + ε by linarith)
    have hn' : (count D (n + 1) : ℝ) ≤ Real.exp (((n + 1 : ℕ) : ℝ) * (htop L - ε)) := by
      rcases Nat.eq_zero_or_pos (count D (n + 1)) with h0 | hpos
      · rw [h0]; simp only [CharP.cast_eq_zero]; positivity
      · have hnr : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [div_lt_iff₀ hnr] at hn
        rw [← Real.exp_log (by exact_mod_cast hpos : (0:ℝ) < count D (n + 1))]
        apply Real.exp_le_exp.mpr
        push_cast
        have : htop D + ε = htop L - ε := by rw [hε]; ring
        rw [← this]; linarith
    exact ⟨_, ε, hεpos, count_le_of_one_level hD (by omega) hn'⟩
  · obtain ⟨N, hN⟩ := heb2 hc
    have h0 : count D (N + 1) = 0 := by
      unfold count
      rw [Set.ncard_eq_zero (level_finite D _)]
      ext w
      simp only [level, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hw hl; have := hN w hw; omega
    have hn' : (count D (N + 1) : ℝ) ≤ Real.exp (((N + 1 : ℕ) : ℝ) * (htop L - 1)) := by
      rw [h0]; simp only [CharP.cast_eq_zero]; positivity
    exact ⟨_, 1, one_pos, count_le_of_one_level hD (by omega) hn'⟩

end Gap

end AlmostSpecG2
