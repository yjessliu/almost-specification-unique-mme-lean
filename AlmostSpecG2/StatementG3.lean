import AlmostSpecG2.Statement

/-!
# Almost specification with three mistakes per word: statements

This file is the frozen statement file for the extension from `g ≤ 2` to `g ≤ 3`. It adds one
definition (the junction property) and the new claims, as `def … : Prop`. Everything else
(languages, entropy, almost specification, measures, measure centre, the cited results) is taken
unchanged from `Statement.lean`. Proofs are in `MainG3.lean`; `Axioms.lean` checks each proof
against the corresponding `Prop` by type.
-/

open MeasureTheory

namespace AlmostSpecG2

section Junction

variable {α : Type*} [DecidableEq α]

/-- The junction property `J(a,b)`: any two words `c, x` of `L` can be concatenated into a word
of `L` after changing at most `a` letters of the left word `c` and at most `b` letters of the
right word `x` (the changed words keep their lengths). `J(m,0)` is left almost specification
with constant mistake function `m` (Climenhaga–Pavlov, Def. LASdef), `J(0,m)` the right version,
and almost specification with `g ≤ m` gives `J(m,m)`. -/
def Junction (a b : ℕ) (L : Set (List α)) : Prop :=
  ∀ c ∈ L, ∀ x ∈ L, ∃ c' x' : List α, c'.length = c.length ∧ x'.length = x.length ∧
    ham c c' ≤ a ∧ ham x x' ≤ b ∧ c' ++ x' ∈ L

end Junction

/-! ## The claims -/

section JunctionClaims

variable (α : Type*) [DecidableEq α]

/-- **Junction lemma (general form).** An irreducible subshift with almost specification with
mistake function `g ≤ m` has `J(m,b)` or `J(a,m)` whenever `a + b ≥ m - 1` (written
`m ≤ a + b + 1`). -/
def JunctionLemma : Prop :=
  ∀ L : Set (List α), IsLang L → Irreducible L →
  ∀ (g : ℕ → ℕ) (m a b : ℕ), (∀ n, g n ≤ m) → AlmostSpec g L → m ≤ a + b + 1 →
    Junction m b L ∨ Junction a m L

/-- **Junction lemma, budget three.** An irreducible subshift with almost specification with
mistake function `g ≤ 3` has `J(3,1)` or `J(1,3)`. -/
def JunctionLemma3 : Prop :=
  ∀ L : Set (List α), IsLang L → Irreducible L →
  ∀ g : ℕ → ℕ, (∀ n, g n ≤ 3) → AlmostSpec g L →
    Junction 3 1 L ∨ Junction 1 3 L

end JunctionClaims

section Claims

variable (α : Type*) [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- **Theorem J.** An irreducible subshift with the junction property `J(1,m)` or `J(m,1)` for
some `m` is entropy minimal. -/
def TheoremJ : Prop :=
  QuasTrow_EntMinSub α → CP_entbigger α →
  ∀ L : Set (List α), IsLang L → Irreducible L →
  ∀ m : ℕ, (Junction 1 m L ∨ Junction m 1 L) → EntropyMinimal L

/-- **Theorem 1, entropy minimality (`g ≤ 3`).** If a subshift has almost specification with
mistake function `g(n) ≤ 3`, its measure centre is entropy minimal. (This part needs only three
of the cited results.) -/
def Theorem1_entMin : Prop :=
  CP_MeasureCentreAS α → QuasTrow_EntMinSub α → CP_entbigger α →
  ∀ L : Set (List α), IsLang L → ∀ g : ℕ → ℕ, (∀ n, g n ≤ 3) → AlmostSpec g L →
    EntropyMinimal (MC L)

/-- **Theorem 1 (`g ≤ 3`).** If a subshift has almost specification with mistake function
`g(n) ≤ 3` (in particular `g ≡ 3`), then its measure centre is entropy minimal, it has exactly
one measure of maximal entropy, and every measure of maximal entropy gives positive mass to every
cylinder of the measure centre. -/
def Theorem1 : Prop :=
  CP_MeasureCentreAS α → QuasTrow_EntMinSub α → CP_entbigger α →
  VariationalPrinciple α → Climenhaga_general α →
  ∀ L : Set (List α), IsLang L → ∀ g : ℕ → ℕ, (∀ n, g n ≤ 3) → AlmostSpec g L →
    EntropyMinimal (MC L) ∧ UniqueMME L ∧
      ∀ μ : Measure (ℤ → α), IsMME L μ → ∀ w ∈ MC L, μ (cyl w) ≠ 0

/-- **Theorem 2.** A nonempty irreducible subshift with the junction property `J(1,m)` or
`J(m,1)` for some `m` is entropy minimal and has exactly one measure of maximal entropy, which
gives positive mass to every cylinder of the subshift. -/
def Theorem2 : Prop :=
  QuasTrow_EntMinSub α → CP_entbigger α → VariationalPrinciple α → Climenhaga_general α →
  ∀ L : Set (List α), IsLang L → [] ∈ L → Irreducible L →
  ∀ m : ℕ, (Junction 1 m L ∨ Junction m 1 L) →
    EntropyMinimal L ∧ UniqueMME L ∧
      ∀ μ : Measure (ℤ → α), IsMME L μ → ∀ w ∈ L, μ (cyl w) ≠ 0

end Claims

end AlmostSpecG2
