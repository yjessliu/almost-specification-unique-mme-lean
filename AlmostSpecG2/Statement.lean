import Mathlib

/-!
# Almost specification with two mistakes per word: statements

This file is the frozen statement file. It contains every definition used in the claims and the
claims themselves as `def … : Prop`. Proofs are in the other files; `Main.lean` checks each proof
against the corresponding `Prop` by type.

Conventions.
* `α` is a finite alphabet. Words are lists. A subshift is represented by its language
  (a factorial, two-sided extendable set of words, `IsLang`); the points of the subshift are
  recovered as `pts L`. The empty language is the empty subshift.
* Topological entropy is `inf_n (1/n) log #L_n`, which equals the usual limit for factorial sets
  (Climenhaga–Pavlov, eq. (hX)).
* Invariant measures are shift-invariant Borel probability measures on the full shift `ℤ → α`
  giving full weight to `pts L`. Measure-theoretic entropy is `inf_n (1/n) H_n(μ)`, with `H_n`
  the entropy of the partition into cylinders of length `n` (equal to the usual limit by
  subadditivity, and to the Kolmogorov–Sinai entropy since this partition generates).
-/

open MeasureTheory

namespace AlmostSpecG2

section Words

variable {α : Type*} [DecidableEq α]

/-- Hamming distance between two words (number of positions, over the common length, where they
differ). It is only used for words of equal length. -/
def ham (u v : List α) : ℕ := (List.zip u v).countP (fun p => p.1 ≠ p.2)

/-- A set of words is factorial if it is closed under taking subwords (factors). -/
def Factorial (L : Set (List α)) : Prop := ∀ u w, w ∈ L → u <:+: w → u ∈ L

/-- The language of a subshift: factorial and extendable to the left and to the right. -/
def IsLang (L : Set (List α)) : Prop :=
  Factorial L ∧ (∀ w ∈ L, ∃ a : α, a :: w ∈ L) ∧ (∀ w ∈ L, ∃ a : α, w ++ [a] ∈ L)

/-- The words of length `n` in `L`. -/
def level (L : Set (List α)) (n : ℕ) : Set (List α) := {w | w ∈ L ∧ w.length = n}

/-- Number of words of length `n` in `L` (always finite when `α` is finite). -/
noncomputable def count (L : Set (List α)) (n : ℕ) : ℕ := (level L n).ncard

/-- Topological entropy `h(L) = inf_{n ≥ 1} (1/n) log #L_n`. -/
noncomputable def htop (L : Set (List α)) : ℝ :=
  ⨅ n : ℕ, Real.log (count L (n + 1)) / (n + 1)

/-- Irreducibility (topological transitivity): any two words can be joined. -/
def Irreducible (L : Set (List α)) : Prop := ∀ u ∈ L, ∀ v ∈ L, ∃ t, u ++ t ++ v ∈ L

/-- Almost specification with mistake function `g` (Climenhaga–Pavlov, Def. ASdef): any finite
sequence of words of `L` can be concatenated into a word of `L` after changing each word `w`
in at most `g |w|` places (the changed words lie in `L`). For bounded `g` the condition
`g(n)/n → 0` of the source holds automatically, so it is not included. -/
def AlmostSpec (g : ℕ → ℕ) (L : Set (List α)) : Prop :=
  ∀ ws : List (List α), (∀ w ∈ ws, w ∈ L) →
    ∃ ws' : List (List α),
      List.Forall₂ (fun w w' => w' ∈ L ∧ w'.length = w.length ∧ ham w w' ≤ g w.length) ws ws' ∧
      ws'.flatten ∈ L

/-- Left almost specification (Climenhaga–Pavlov, Def. LASdef): only the left word is changed. -/
def LeftAlmostSpec (g : ℕ → ℕ) (L : Set (List α)) : Prop :=
  ∀ w₁ ∈ L, ∀ w₂ ∈ L, ∃ w₁' : List α,
    w₁' ∈ L ∧ w₁'.length = w₁.length ∧ ham w₁ w₁' ≤ g w₁.length ∧ w₁' ++ w₂ ∈ L

/-- Entropy minimality (Climenhaga–Pavlov, Def. entmindef): every nonempty proper subshift has
strictly smaller entropy. Subshifts of the subshift with language `L` correspond exactly to
languages `L' ⊆ L` with `IsLang L'`; nonempty means `[] ∈ L'`. -/
def EntropyMinimal (L : Set (List α)) : Prop :=
  ∀ L' : Set (List α), IsLang L' → [] ∈ L' → L' ⊆ L → L' ≠ L → htop L' < htop L

/-- The words that can be extended arbitrarily far on both sides inside `D`. For factorial `D`
this is the language of the subshift `X(D)` of points all of whose subwords lie in `D`. -/
def core (D : Set (List α)) : Set (List α) :=
  {w | ∀ k : ℕ, ∃ u v : List α, u.length = k ∧ v.length = k ∧ u ++ w ++ v ∈ D}

/-- `w₁ u₁ w₂ u₂ ⋯ u_{k-1} w_k` for `ws = [w₁,…,w_k]`, `us = [u₁,…,u_{k-1}]`. -/
def interleave : List (List α) → List (List α) → List α
  | [], _ => []
  | [w], _ => w
  | w :: ws, [] => w ++ interleave ws []
  | w :: ws, u :: us => w ++ u ++ interleave ws us

end Words

section Measures

variable {α : Type*} [DecidableEq α] [MeasurableSpace α]

/-- The left shift on the full shift `ℤ → α`. -/
def shift (x : ℤ → α) : ℤ → α := fun n => x (n + 1)

/-- The word `x(i) x(i+1) ⋯ x(i+n-1)`. -/
def window (x : ℤ → α) (i : ℤ) (n : ℕ) : List α := List.ofFn (fun k : Fin n => x (i + k))

/-- The points of the subshift with language `L`: all their subwords lie in `L`. -/
def pts (L : Set (List α)) : Set (ℤ → α) := {x | ∀ (i : ℤ) (n : ℕ), window x i n ∈ L}

/-- The cylinder of the word `w` at position `0`. -/
def cyl (w : List α) : Set (ℤ → α) := {x | window x 0 w.length = w}

/-- `μ` is a shift-invariant probability measure on the subshift with language `L`. -/
def IsInvProb (L : Set (List α)) (μ : Measure (ℤ → α)) : Prop :=
  IsProbabilityMeasure μ ∧ MeasurePreserving shift μ μ ∧ μ (pts L)ᶜ = 0

/-- Entropy of the partition into cylinders of length `n`. -/
noncomputable def Hn (μ : Measure (ℤ → α)) (n : ℕ) [Fintype α] : ℝ :=
  ∑ w : Fin n → α, Real.negMulLog (μ (cyl (List.ofFn w))).toReal

/-- Measure-theoretic entropy `h(μ) = inf_{n ≥ 1} (1/n) H_n(μ)`. -/
noncomputable def hmu [Fintype α] (μ : Measure (ℤ → α)) : ℝ := ⨅ n : ℕ, Hn μ (n + 1) / (n + 1)

/-- A measure of maximal entropy of the subshift with language `L`. -/
def IsMME [Fintype α] (L : Set (List α)) (μ : Measure (ℤ → α)) : Prop :=
  IsInvProb L μ ∧ hmu μ = htop L

/-- Intrinsic ergodicity: exactly one measure of maximal entropy. -/
def UniqueMME [Fintype α] (L : Set (List α)) : Prop := ∃! μ : Measure (ℤ → α), IsMME L μ

/-- The language of the measure centre `X^` (the closure of the union of the supports of all
invariant measures): the words whose cylinder has positive mass for some invariant measure. -/
def MC (L : Set (List α)) : Set (List α) := {w | ∃ μ, IsInvProb L μ ∧ μ (cyl w) ≠ 0}

end Measures

/-! ## Cited published results, stated as hypotheses -/

section Cited

variable (α : Type*) [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- Climenhaga–Pavlov, arXiv 1605.05354, Thm. measure-center-2 (the almost specification part,
for constant mistake functions): the measure centre inherits almost specification. -/
def CP_MeasureCentreAS : Prop :=
  ∀ L : Set (List α), IsLang L → ∀ m : ℕ,
    AlmostSpec (fun _ => m) L → AlmostSpec (fun _ => m) (MC L)

/-- Climenhaga–Pavlov, arXiv 1605.05354, Thm. LASentmin: an irreducible subshift with left
almost specification for a constant mistake function is entropy minimal. -/
def CP_LASentmin : Prop :=
  ∀ L : Set (List α), IsLang L → Irreducible L → ∀ m : ℕ,
    LeftAlmostSpec (fun _ => m) L → EntropyMinimal L

/-- Quas–Trow, Prop. 2.8 (as used in the proof of Climenhaga–Pavlov Thm. LASentmin): every
nonempty subshift contains an entropy minimal nonempty subshift of the same entropy. -/
def QuasTrow_EntMinSub : Prop :=
  ∀ L : Set (List α), IsLang L → [] ∈ L →
    ∃ Y : Set (List α), IsLang Y ∧ [] ∈ Y ∧ Y ⊆ L ∧ htop Y = htop L ∧ EntropyMinimal Y

/-- Climenhaga–Pavlov, arXiv 1605.05354, Lemma entbigger (`h(X(D)) = h(D)` for factorial `D`),
in language form: `core D` is the language of `X(D)`; if `X(D)` is empty then, by compactness,
`D` has no words of large length (this is the case `h(D) = -∞` of the lemma). -/
def CP_entbigger : Prop :=
  ∀ D : Set (List α), Factorial D →
    ([] ∈ core D → htop D = htop (core D)) ∧
    ([] ∉ core D → ∃ N : ℕ, ∀ w ∈ D, w.length < N)

/-- The variational principle (Walters, Thm. 8.6) together with the existence of a measure of
maximal entropy (upper semicontinuity of entropy), for a nonempty subshift. -/
def VariationalPrinciple : Prop :=
  ∀ L : Set (List α), IsLang L → [] ∈ L →
    (∀ μ : Measure (ℤ → α), IsInvProb L μ → hmu μ ≤ htop L) ∧ ∃ μ, IsMME L μ

/-- Climenhaga, arXiv 2507.18779, Thm. thm:general, for a nonempty shift space. Conditions:
(I) decomposition, (II') finiteness of `Q` (stated as summability of both factors),
(III) four-word specification in `G` with gluing words of a fixed length `T`,
(IV') same-length specification in `G` with gluing words of a fixed length `τ`.
(The requirements `T ≥ 1`, `τ ≥ 1` and the two summabilities only strengthen the hypotheses.) -/
def Climenhaga_general : Prop :=
  ∀ L : Set (List α), IsLang L → [] ∈ L →
  ∀ Cp G Cs : Set (List α), Cp ⊆ L → G ⊆ L → Cs ⊆ L →
    -- (I)
    (∀ w ∈ L, ∃ up ∈ Cp, ∃ v ∈ G, ∃ us ∈ Cs, w = up ++ v ++ us) →
    -- (II')
    (Summable (fun i : ℕ => (count Cp i : ℝ) * Real.exp (-(i * htop L))) ∧
      Summable (fun i : ℕ => (count Cs i : ℝ) * Real.exp (-(i * htop L)))) →
    -- (III)
    (∃ T : ℕ, 1 ≤ T ∧ ∀ u ∈ G, ∀ v ∈ G, ∀ w ∈ G, ∀ x ∈ G, ∃ p q r : List α,
      p ∈ L ∧ q ∈ L ∧ r ∈ L ∧ p.length = T ∧ q.length = T ∧ r.length = T ∧
      u ++ p ++ v ++ q ++ w ++ r ++ x ∈ L) →
    -- (IV')
    (∃ τ : ℕ, 1 ≤ τ ∧ ∀ n : ℕ, ∀ ws : List (List α), ws ≠ [] →
      (∀ w ∈ ws, w ∈ G ∧ w.length = n) →
      ∃ us : List (List α), us.length + 1 = ws.length ∧
        (∀ u ∈ us, u ∈ L ∧ u.length = τ) ∧ interleave ws us ∈ L) →
    UniqueMME L

end Cited

/-! ## The claims -/

section Claims

variable (α : Type*) [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- **Theorem E.** If a subshift has almost specification with mistake function `g(n) ≤ 2`,
its measure centre is entropy minimal. -/
def TheoremE : Prop :=
  CP_MeasureCentreAS α → CP_LASentmin α → QuasTrow_EntMinSub α → CP_entbigger α →
  ∀ L : Set (List α), IsLang L → ∀ g : ℕ → ℕ, (∀ n, g n ≤ 2) → AlmostSpec g L →
    EntropyMinimal (MC L)

/-- **Theorem E, consequence for measures.** Under the same hypotheses every measure of maximal
entropy gives positive mass to every cylinder of the measure centre (it is fully supported on
`X^`); in particular no two measures of maximal entropy have disjoint supports. -/
def TheoremE_fullSupport : Prop :=
  CP_MeasureCentreAS α → CP_LASentmin α → QuasTrow_EntMinSub α → CP_entbigger α →
  VariationalPrinciple α →
  ∀ L : Set (List α), IsLang L → ∀ g : ℕ → ℕ, (∀ n, g n ≤ 2) → AlmostSpec g L →
    ∀ μ : Measure (ℤ → α), IsMME L μ → ∀ w ∈ MC L, μ (cyl w) ≠ 0

/-- **Theorem U.** Almost specification with a bounded mistake function plus entropy minimality
of the measure centre gives a unique measure of maximal entropy. -/
def TheoremU : Prop :=
  CP_MeasureCentreAS α → CP_entbigger α → VariationalPrinciple α → Climenhaga_general α →
  ∀ L : Set (List α), IsLang L → ∀ (g : ℕ → ℕ) (m : ℕ), (∀ n, g n ≤ m) → AlmostSpec g L →
    EntropyMinimal (MC L) → UniqueMME L

/-- **Corollary U2.** Almost specification with mistake function `g(n) ≤ 2` (in particular
`g ≡ 2`) implies intrinsic ergodicity. -/
def CorollaryU2 : Prop :=
  CP_MeasureCentreAS α → CP_LASentmin α → QuasTrow_EntMinSub α → CP_entbigger α →
  VariationalPrinciple α → Climenhaga_general α →
  ∀ L : Set (List α), IsLang L → ∀ g : ℕ → ℕ, (∀ n, g n ≤ 2) → AlmostSpec g L →
    UniqueMME L

end Claims

end AlmostSpecG2
