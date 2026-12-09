import AlmostSpecG2.StatementG3
import AlmostSpecG2.Words

/-! # The junction lemma: almost specification with `g ≤ m` on an irreducible subshift gives
`J(m,b)` or `J(a,m)` when `a + b ≥ m - 1` (three-word chain and pigeonhole). -/

set_option linter.unusedSectionVars false

namespace AlmostSpecG2

variable {α : Type*} [DecidableEq α]

/-- Three-word almost specification. -/
lemma as_three {L : Set (List α)} {g : ℕ → ℕ} {m : ℕ} (hAS : AlmostSpec g L)
    (hg : ∀ n, g n ≤ m) {a b c : List α} (ha : a ∈ L) (hb : b ∈ L) (hc : c ∈ L) :
    ∃ a' b' c' : List α, a'.length = a.length ∧ b'.length = b.length ∧ c'.length = c.length ∧
      ham a a' ≤ m ∧ ham b b' ≤ m ∧ ham c c' ≤ m ∧ a' ++ b' ++ c' ∈ L := by
  obtain ⟨ws', h2, hfl⟩ := hAS [a, b, c] (by simp [ha, hb, hc])
  rcases h2 with _ | ⟨⟨-, ha2, ha3⟩, h2⟩
  rcases h2 with _ | ⟨⟨-, hb2, hb3⟩, h3⟩
  rcases h3 with _ | ⟨⟨-, hc2, hc3⟩, h4⟩
  rcases h4 with _ | _
  exact ⟨_, _, _, ha2, hb2, hc2, ha3.trans (hg _), hb3.trans (hg _), hc3.trans (hg _),
    by simpa [List.append_assoc] using hfl⟩

/-- Monotonicity of the junction property in both budgets. -/
lemma Junction.mono {L : Set (List α)} {a b a' b' : ℕ} (h : Junction a b L) (ha : a ≤ a')
    (hb : b ≤ b') : Junction a' b' L := by
  intro c hc x hx
  obtain ⟨c', x', h1, h2, h3, h4, h5⟩ := h c hc x hx
  exact ⟨c', x', h1, h2, h3.trans ha, h4.trans hb, h5⟩

/-- Almost specification with a bounded mistake function gives two-word gluing. -/
lemma junction_of_AS {L : Set (List α)} {g : ℕ → ℕ} {m : ℕ} (hAS : AlmostSpec g L)
    (hg : ∀ n, g n ≤ m) : Junction m m L := by
  intro a ha b hb
  obtain ⟨ws', h2, hfl⟩ := hAS [a, b] (by simp [ha, hb])
  rcases h2 with _ | ⟨⟨-, ha2, ha3⟩, h2⟩
  rcases h2 with _ | ⟨⟨-, hb2, hb3⟩, h3⟩
  rcases h3 with _ | _
  exact ⟨_, _, ha2, hb2, ha3.trans (hg _), hb3.trans (hg _), by simpa using hfl⟩

/-- **Junction lemma (general form).** -/
theorem junction_lemma {L : Set (List α)} (hL : IsLang L) (hirr : Irreducible L)
    {g : ℕ → ℕ} {m a b : ℕ} (hg : ∀ n, g n ≤ m) (hAS : AlmostSpec g L) (hm : m ≤ a + b + 1) :
    Junction m b L ∨ Junction a m L := by
  by_contra hc
  rw [not_or] at hc
  obtain ⟨h1, h2⟩ := hc
  unfold Junction at h1 h2
  push Not at h1 h2
  obtain ⟨u, hu, v, hv, hf1⟩ := h1
  obtain ⟨u2, hu2, v2, hv2, hf2⟩ := h2
  obtain ⟨t, ht⟩ := hirr v hv u2 hu2
  obtain ⟨u', M', v2', hu'l, hM'l, hv2'l, hu'h, hM'h, hv2'h, hmem⟩ :=
    as_three hAS hg hu ht hv2
  obtain ⟨v', R', rfl, hv'l, hR'l⟩ := exists_split_of_length (u₁ := v) (u₂ := t ++ u2) (w := M')
    (by simpa using hM'l)
  obtain ⟨t', u2', rfl, ht'l, hu2'l⟩ := exists_split_of_length (u₁ := t) (u₂ := u2) (w := R')
    (by simpa using hR'l)
  rw [List.append_assoc, ham_append _ _ hv'l.symm, ham_append _ _ ht'l.symm] at hM'h
  have hm1 : u' ++ v' ∈ L := hL.factorial.left (v := t' ++ u2' ++ v2')
    (by simpa [List.append_assoc] using hmem)
  have hm2 : u2' ++ v2' ∈ L := hL.factorial.right (u := u' ++ v' ++ t')
    (by simpa [List.append_assoc] using hmem)
  have e1 : b < ham v v' := by
    by_contra h; push Not at h
    exact hf1 u' v' hu'l hv'l hu'h h hm1
  have e2 : a < ham u2 u2' := by
    by_contra h; push Not at h
    exact hf2 u2' v2' hu2'l hv2'l h hv2'h hm2
  omega

/-- **Junction lemma, budget three.** -/
theorem junction_lemma3 {L : Set (List α)} (hL : IsLang L) (hirr : Irreducible L)
    {g : ℕ → ℕ} (hg : ∀ n, g n ≤ 3) (hAS : AlmostSpec g L) :
    Junction 3 1 L ∨ Junction 1 3 L :=
  junction_lemma (a := 1) (b := 1) hL hirr hg hAS (by norm_num)

end AlmostSpecG2
