import AlmostSpecG2.Count
import AlmostSpecG2.Harmonic

/-! # Theorem E, core: an irreducible subshift with almost specification `g ≡ 2` is entropy
minimal (a direct counting proof, using left frames). -/

set_option linter.unusedSectionVars false

namespace AlmostSpecG2

open Classical

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma many_copies {L : Set (List α)} (hirr : Irreducible L) {o : List α} (ho : o ∈ L) :
    ∀ k, ∃ ω ∈ L, HasCopies o (k + 1) ω
  | 0 => ⟨o, ho, [], [], by simp, trivial⟩
  | k + 1 => by
    obtain ⟨ω, hω, hc⟩ := many_copies hirr ho k
    obtain ⟨t, ht⟩ := hirr o ho ω hω
    exact ⟨o ++ t ++ ω, ht, [], t ++ ω, by simp [List.append_assoc], hc.prepend t⟩

lemma ham_take_mono {u v : List α} (h : u.length = v.length) {k k' : ℕ} (hk : k ≤ k') :
    ham (u.take k) (v.take k) ≤ ham (u.take k') (v.take k') := by
  have := ham_take_drop (u := u.take k') (v := v.take k') (by simp [h]) k
  rw [List.take_take, List.take_take, min_eq_left hk] at this
  omega

/-- The forcing step: a spacer ending (after changes) in a word near `u` cannot be followed by
`x` when `(u, x)` is a frame. -/
lemma frame_forces {L : Set (List α)} (hL : IsLang L) {u x : List α}
    (hframe : ∀ u', u' ∈ L → u'.length = u.length → ham u u' ≤ 2 → u' ++ x ∉ L)
    {c₀ c' B' : List α} (hc'len : c'.length = (c₀ ++ u).length) (hc'h : ham (c₀ ++ u) c' ≤ 2)
    (hB'len : x.length ≤ B'.length) (hcB : c' ++ B' ∈ L) :
    1 ≤ ham x (B'.take x.length) := by
  by_contra h0
  have hx : B'.take x.length = x :=
    (ham_eq_zero (by simp; omega) (by omega)).symm
  obtain ⟨c1, ū, rfl, h1, h2⟩ := exists_split_of_length (u₁ := c₀) (u₂ := u) (w := c')
    (by simpa using hc'len)
  rw [ham_append _ _ h1.symm] at hc'h
  have hB' : B' = x ++ B'.drop x.length := by
    conv_lhs => rw [← List.take_append_drop x.length B', hx]
  have hmem : ū ++ x ∈ L := by
    rw [hB'] at hcB
    exact hL.factorial.mid (u := c1) (w := B'.drop x.length) (by simpa [List.append_assoc] using hcB)
  exact hframe ū (hL.factorial.left hmem) h2 (by omega) hmem

/-- **Blocks and spacers.** Given a left frame `(u₀, x₀)`, either some frame has its far word
in `Y` (case B1) or every word of `L` can be fixed to precede any word of `Y` and a cap is built
from the maximal pair (case B2). Either way blocks `P(y) y` and a spacer `c` exist so that one
change of every block is forced into its first `e + |β|` letters. -/
theorem glue_data {L : Set (List α)} (hL : IsLang L) (hirr : Irreducible L)
    {u0 x0 : List α} (hu0 : u0 ∈ L) (hx0 : x0 ∈ L)
    (hframe : ∀ u', u' ∈ L → u'.length = u0.length → ham u0 u' ≤ 2 → u' ++ x0 ∉ L)
    {Y : Set (List α)} (hY : IsLang Y) (h0Y : [] ∈ Y) (hYL : Y ⊆ L) {o : List α} (hoL : o ∈ L) :
    ∃ (β c : List α) (e : ℕ) (P : List α → List α), β ∈ Y ∧ β ≠ [] ∧ c ∈ L ∧
      HasCopies o 5 c ∧ (∀ y, (P y).length = e) ∧ (∀ y ∈ Y, β <+: y → P y ++ y ∈ L) ∧
      (∀ y ∈ Y, β <+: y → ∀ c' B' : List α, c'.length = c.length → ham c c' ≤ 2 →
        B'.length = (P y ++ y).length → c' ++ B' ∈ L →
        1 ≤ ham ((P y ++ y).take (e + β.length)) (B'.take (e + β.length))) := by
  obtain ⟨ω, hω, hωc⟩ := many_copies hirr hoL 4
  by_cases hB1 : ∃ b ∈ Y, ∃ q ∈ L, ∀ q', q' ∈ L → q'.length = q.length → ham q q' ≤ 2 →
      q' ++ b ∉ L
  · obtain ⟨b, hb, q, hq, hfr⟩ := hB1
    have hbne : b ≠ [] := by
      rintro rfl; exact hfr q hq rfl (by simp) (by simpa using hq)
    obtain ⟨r, hr⟩ := hirr ω hω q hq
    refine ⟨b, ω ++ r ++ q, 0, fun _ => [], hb, hbne, hr,
      by simpa [List.append_assoc] using (hωc.append (r ++ q)), fun _ => rfl,
      fun y hy _ => by simpa using hYL hy, ?_⟩
    intro y hy hβ c' B' hc'len hc'h hB'len hcB
    simp only [List.nil_append, zero_add] at hB'len ⊢
    have hyb : y.take b.length = b := by
      obtain ⟨s, rfl⟩ := hβ; simp
    rw [hyb]
    exact frame_forces hL hfr (c₀ := ω ++ r) (by simpa [List.append_assoc] using hc'len)
      (by simpa [List.append_assoc] using hc'h)
      (by rw [hB'len]; obtain ⟨s, rfl⟩ := hβ; simp) hcB
  · push Not at hB1
    -- the maximal pair, one-sided
    set NeedsE : List α → List α → ℕ → Prop := fun q b i =>
      ∀ q', q'.length = q.length → q' ++ b ∈ L → i ≤ ham q q'
    set iE := Nat.findGreatest (fun i => ∃ q ∈ L, ∃ b ∈ Y, NeedsE q b i) 2
    have h0L : [] ∈ L := hL.factorial.nil_mem hu0
    obtain ⟨q0, hq0, b0, hb0, hN⟩ : ∃ q ∈ L, ∃ b ∈ Y, NeedsE q b iE :=
      Nat.findGreatest_spec (P := fun i => ∃ q ∈ L, ∃ b ∈ Y, NeedsE q b i) (m := 0)
          (Nat.zero_le _) ⟨[], h0L, [], h0Y, fun _ _ _ => Nat.zero_le _⟩
    have hall : ∀ q ∈ L, ∀ b ∈ Y, ∃ q', q'.length = q.length ∧ ham q q' ≤ iE ∧ q' ++ b ∈ L := by
      intro q hq b hb
      by_contra hc
      push Not at hc
      have hN1 : NeedsE q b (iE + 1) := by
        intro q' h1 h2
        by_contra h3; push Not at h3
        exact absurd h2 (hc q' h1 (by omega))
      by_cases hle : iE + 1 ≤ 2
      · exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) hle ⟨q, hq, b, hb, hN1⟩
      · obtain ⟨q', h1, h2, h3, h4⟩ := hB1 b hb q hq
        have := hN1 q' h2 h4
        omega
    obtain ⟨a, ha⟩ := hY.2.2 b0 hb0
    set β := b0 ++ [a]
    have hNβ : NeedsE q0 β iE := fun q' h1 h2 =>
      hN q' h1 (hL.factorial.left (v := [a]) (by simpa [β, List.append_assoc] using h2))
    obtain ⟨t, ht⟩ := hirr x0 hx0 q0 hq0
    set d := x0 ++ t
    have hcap : ∀ y ∈ Y, β <+: y → ∃ q'', q''.length = q0.length ∧ d ++ q'' ++ y ∈ L := by
      intro y hy hβy
      obtain ⟨Q, hQlen, hQh, hQy⟩ := hall (d ++ q0) (by simpa [d] using ht) y hy
      obtain ⟨d', q'', rfl, hd', hq''⟩ := exists_split_of_length (u₁ := d) (u₂ := q0) (w := Q)
        (by simpa using hQlen)
      rw [ham_append _ _ hd'.symm] at hQh
      have hmid : q'' ++ β ∈ L := by
        obtain ⟨s, rfl⟩ := hβy
        exact hL.factorial.mid (u := d') (w := s) (by simpa [List.append_assoc] using hQy)
      have := hNβ q'' hq'' hmid
      have hdd : d' = d := (ham_eq_zero hd'.symm (by omega)).symm
      subst hdd
      exact ⟨q'', hq'', hQy⟩
    set P : List α → List α := fun y =>
      if h : y ∈ Y ∧ β <+: y then d ++ Classical.choose (hcap y h.1 h.2) else d ++ q0
    have hPlen : ∀ y, (P y).length = d.length + q0.length := by
      intro y; simp only [P]; split_ifs with h
      · rw [List.length_append, (Classical.choose_spec (hcap y h.1 h.2)).1]
      · simp
    have hPpre : ∀ y, x0 <+: P y := by
      intro y; simp only [P, d]; split_ifs <;> simp [List.append_assoc]
    obtain ⟨r, hr⟩ := hirr ω hω u0 hu0
    refine ⟨β, ω ++ r ++ u0, d.length + q0.length, P, ha, by simp [β], hr,
      by simpa [List.append_assoc] using (hωc.append (r ++ u0)), hPlen, ?_, ?_⟩
    · intro y hy hβy
      have h := Classical.choose_spec (hcap y hy hβy)
      simp only [P, dif_pos (And.intro hy hβy)]
      exact h.2
    · intro y hy hβy c' B' hc'len hc'h hB'len hcB
      have hdx : x0.length ≤ d.length := by simp [d]
      have hyβ : β.length ≤ y.length := hβy.length_le
      have hx0len : x0.length ≤ d.length + q0.length + β.length := by omega
      have hf := frame_forces hL hframe (c₀ := ω ++ r) (c' := c') (B' := B')
        (by simpa [List.append_assoc] using hc'len) (by simpa [List.append_assoc] using hc'h)
        (by rw [hB'len, List.length_append, hPlen]; omega) hcB
      have htk : (P y ++ y).take x0.length = x0 := by
        obtain ⟨s, hs⟩ := hPpre y
        rw [← hs]; simp [List.append_assoc]
      have := ham_take_mono (u := P y ++ y) (v := B') hB'len.symm hx0len
      rw [htk] at this
      omega

section Core
variable [MeasurableSpace α] [MeasurableSingletonClass α]

/-- No proper entropy-minimal subshift of full entropy (the heart of Theorem E). -/
theorem no_fullentropy_sub (heb : CP_entbigger α) {L : Set (List α)} (hL : IsLang L)
    (hirr : Irreducible L) (hAS : AlmostSpec (fun _ => 2) L) {u0 x0 : List α} (hu0 : u0 ∈ L)
    (hx0 : x0 ∈ L) (hframe : ∀ u', u' ∈ L → u'.length = u0.length → ham u0 u' ≤ 2 → u' ++ x0 ∉ L)
    {Y : Set (List α)} (hY : IsLang Y) (h0Y : [] ∈ Y) (hYL : Y ⊆ L) (hYmin : EntropyMinimal Y)
    (hent : htop Y = htop L) {o : List α} (hoL : o ∈ L) (hoY : o ∉ Y) : False := by
  have h0 : [] ∈ L := hYL h0Y
  obtain ⟨β, c, e, P, hβ, hβne, hc, hco, hPlen, hB, hforce⟩ :=
    glue_data hL hirr hu0 hx0 hframe hY h0Y hYL hoL
  set τ := c.length + e with hτ
  set N := τ + 1 with hNdef
  have hN1 : 1 ≤ N := by omega
  have hglue := glue_generic hL.factorial hAS hc hco P hPlen hB hforce
  have hq : 0 < Fintype.card α := by
    obtain ⟨x, -⟩ := List.exists_mem_of_ne_nil β hβne
    exact Fintype.card_pos_iff.mpr ⟨x⟩
  set q := Fintype.card α
  set W : ℕ → Finset (List α) := fun i => (wordsOfLen ((i + 1) * N)).filter (· ∈ SW Y β)
  have hS : ∀ i, ∃ S ⊆ W i, (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 3 ≤ ham x y) ∧
      (W i).card ≤ S.card * (4 * q ^ 2 * ((i + 1) * N + 1)) := fun i =>
    exists_separated (W i) ((i + 1) * N) (by
      intro w hw; simp only [W, Finset.mem_filter, mem_wordsOfLen] at hw; exact hw.1) hq
  choose S hSW hSsep hScard using hS
  have hSmem : ∀ i, ∀ y ∈ S i, y ∈ Y ∧ β <+: y ∧ y.length = (i + 1) * N := by
    intro i y hy
    have := hSW i hy
    simp only [W, Finset.mem_filter, mem_wordsOfLen] at this
    exact ⟨this.2.1, this.2.2, this.1⟩
  set h := htop L with hh
  obtain ⟨t, ht⟩ := harmonic_blocks heb hY h0Y hYmin hβ hβne hN1
    (16 * q ^ 2 * Real.exp (h * τ))
  rw [hent] at ht
  set F := (Finset.range t).biUnion S
  have hFmem : ∀ y ∈ F, ∃ i < t, y ∈ S i := by
    intro y hy; simpa [F] using hy
  have hFprop : ∀ y ∈ (F : Set (List α)), y ∈ Y ∧ β <+: y ∧ N ∣ y.length := by
    intro y hy
    obtain ⟨i, -, hi⟩ := hFmem y hy
    obtain ⟨h1, h2, h3⟩ := hSmem i y hi
    exact ⟨h1, h2, ⟨i + 1, by rw [h3, mul_comm]⟩⟩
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
  have hglue' : ∀ ys : List (List α), (∀ y ∈ ys, y ∈ F) →
      ∃ out, List.Forall₂ (Good o β τ) ys out ∧ flat out ∈ L := fun ys hys =>
    hglue ys (fun y hy => ⟨(hFprop y (hys y hy)).1, (hFprop y (hys y hy)).2.1⟩)
  have hinj := @inject α _ _ Y o β τ N (F : Set (List α)) hY.factorial hoY hN1 (by omega)
    hFprop hFsep
  set Λ := τ + t * N + 1
  have hΛ : ∀ y ∈ F, τ + y.length ≤ Λ := by
    intro y hy
    obtain ⟨i, hi, hiy⟩ := hFmem y hy
    rw [(hSmem i y hiy).2.2]
    have : (i + 1) * N ≤ t * N := Nat.mul_le_mul_right _ (by omega)
    omega
  have hwc := weighted_count (L := L) F h hglue'
    (fun h1 _ _ h2 h3 h4 h5 h6 => hinj h1 h2 (fun y hy => by simpa using h3 y hy)
      (fun y hy => by simpa using h4 y hy) h5 h6) hΛ
  -- θ ≥ 2
  have hθ : 2 ≤ ∑ y ∈ F, Real.exp (-(h * (τ + y.length))) := by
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
        Real.exp (-(h * τ)) / (8 * q ^ 2) * ((count (SW Y β) ((i + 1) * N) : ℝ) *
          Real.exp (-(h * ((i + 1) * N : ℕ))) / ((i + 1) * N : ℕ)) ≤
        ∑ y ∈ S i, Real.exp (-(h * (τ + y.length))) := by
      intro i _
      set m := (i + 1) * N
      have hm1 : 1 ≤ m := by simp only [m]; nlinarith
      have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm1
      rw [Finset.sum_congr rfl (fun y hy => by rw [(hSmem i y hy).2.2]), Finset.sum_const,
        nsmul_eq_mul]
      have hc1 : (count (SW Y β) m : ℝ) ≤ (S i).card * (8 * q ^ 2 * m) := by
        have h1 := hScard i
        rw [show (W i).card = count (SW Y β) m from (count_eq_card _ _).symm] at h1
        have h2 : (count (SW Y β) m : ℝ) ≤ (S i).card * (4 * q ^ 2 * (m + 1)) := by
          exact_mod_cast h1
        have h3 : (4 * (q : ℝ) ^ 2 * (m + 1)) ≤ 8 * q ^ 2 * m := by nlinarith [sq_nonneg (q:ℝ)]
        exact h2.trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _))
      have hqr : (0 : ℝ) < q := by exact_mod_cast hq
      have hexp : Real.exp (-(h * ((τ : ℝ) + (m : ℝ)))) =
          Real.exp (-(h * τ)) * Real.exp (-(h * m)) := by
        rw [← Real.exp_add]; ring_nf
      rw [hexp]
      have hpos1 : 0 < Real.exp (-(h * τ)) := Real.exp_pos _
      have hpos2 : 0 < Real.exp (-(h * m)) := Real.exp_pos _
      rw [show Real.exp (-(h * τ)) / (8 * q ^ 2) * (count (SW Y β) m * Real.exp (-(h * m)) / m) =
        (count (SW Y β) m / (8 * q ^ 2 * m)) * (Real.exp (-(h * τ)) * Real.exp (-(h * m))) by
          field_simp]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [div_le_iff₀ (by positivity)]
      exact hc1
    have hsum := Finset.sum_le_sum hterm
    rw [← Finset.mul_sum] at hsum
    have hpos : 0 ≤ Real.exp (-(h * τ)) / (8 * q ^ 2) := by positivity
    have := mul_le_mul_of_nonneg_left ht hpos
    have heq : Real.exp (-(h * τ)) / (8 * q ^ 2) * (16 * q ^ 2 * Real.exp (h * τ)) = 2 := by
      have hqr : (0 : ℝ) < q := by exact_mod_cast hq
      rw [show Real.exp (-(h * τ)) / (8 * q ^ 2) * (16 * q ^ 2 * Real.exp (h * τ)) =
        2 * (Real.exp (-(h * τ)) * Real.exp (h * τ)) by field_simp; ring]
      rw [← Real.exp_add]; simp
    linarith
  exact no_big_theta hL h0 (Λ := Λ) (by omega) hθ (fun k => hwc k)

/-- **Theorem E, core.** An irreducible subshift with almost specification `g ≡ 2` is entropy
minimal. Inputs: Climenhaga–Pavlov LASentmin (case of left almost specification),
Quas–Trow (a full-entropy entropy-minimal subshift), Climenhaga–Pavlov entbigger. -/
theorem entMin_core (hlas : CP_LASentmin α) (hqt : QuasTrow_EntMinSub α) (heb : CP_entbigger α)
    {L : Set (List α)} (hL : IsLang L) (hirr : Irreducible L) (hAS : AlmostSpec (fun _ => 2) L) :
    EntropyMinimal L := by
  intro L' hL' h0' hsub hne
  by_cases hLAS : LeftAlmostSpec (fun _ => 2) L
  · exact hlas L hL hirr 2 hLAS L' hL' h0' hsub hne
  · unfold LeftAlmostSpec at hLAS
    push Not at hLAS
    obtain ⟨u0, hu0, x0, hx0, hframe⟩ := hLAS
    by_contra hge
    push Not at hge
    obtain ⟨Y, hY, h0Y, hYL', hYent, hYmin⟩ := hqt L' hL' h0'
    have hYL := hYL'.trans hsub
    have hent : htop Y = htop L := le_antisymm (htop_mono hYL) (hYent ▸ hge)
    obtain ⟨o, hoL, hoY⟩ : ∃ o ∈ L, o ∉ Y := by
      by_contra h
      push Not at h
      exact hne (Set.Subset.antisymm hsub (fun w hw => hYL' (h w hw)))
    exact no_fullentropy_sub heb hL hirr hAS hu0 hx0
      (fun u' h1 h2 h3 => hframe u' h1 h2 h3) hY h0Y hYL hYmin hent hoL hoY

end Core

end AlmostSpecG2
