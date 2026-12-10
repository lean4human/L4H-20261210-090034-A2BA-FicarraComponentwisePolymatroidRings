import Mathlib

open scoped BigOperators

abbrev Ficarra43.Exponent (n : ℕ) := Fin n → ℕ

def Ficarra43.Facets {n : ℕ} (P : Set (Ficarra43.Exponent n)) :
    Set (Ficarra43.Exponent n) :=
  {a | a ∈ P ∧ ∀ b ∈ P, a ≤ b → b = a}

def Ficarra43.FacetIdealExponent {n : ℕ}
    (P : Set (Ficarra43.Exponent n)) (a : Ficarra43.Exponent n) : Prop :=
  ∃ b ∈ Ficarra43.Facets P, b ≤ a

def Ficarra43.ComponentwiseDiscretePolymatroid {n : ℕ}
    (P : Set (Ficarra43.Exponent n)) : Prop :=
  P.Finite ∧
  (∀ a ∈ P, ∀ b, b ≤ a → b ∈ P) ∧
  (∀ i : Fin n, Pi.single i (1 : ℕ) ∈ P) ∧
  ∀ a b, Ficarra43.FacetIdealExponent P a → Ficarra43.FacetIdealExponent P b →
    (∑ k, a k) = (∑ k, b k) →
    ∀ i, b i < a i →
    ∃ j, a j < b j ∧
      Ficarra43.FacetIdealExponent P
        (a - Pi.single i (1 : ℕ) + Pi.single j (1 : ℕ))

noncomputable def Ficarra43.HeightOneMonomial (K : Type*) [Field K] {n : ℕ}
    (a : Ficarra43.Exponent n) : MvPolynomial (Option (Fin n)) K :=
  (∏ i : Fin n, MvPolynomial.X (some i) ^ a i) * MvPolynomial.X none

noncomputable def Ficarra43.FullAlgebra (K : Type*) [Field K] {n : ℕ}
    (P : Set (Ficarra43.Exponent n)) : Subalgebra K (MvPolynomial (Option (Fin n)) K) :=
  Algebra.adjoin K (Ficarra43.HeightOneMonomial K '' P)

noncomputable def Ficarra43.BaseAlgebra (K : Type*) [Field K] {n : ℕ}
    (P : Set (Ficarra43.Exponent n)) : Subalgebra K (MvPolynomial (Option (Fin n)) K) :=
  Algebra.adjoin K (Ficarra43.HeightOneMonomial K '' Ficarra43.Facets P)

noncomputable def Ficarra43.ReesAlgebra (K : Type*) [Field K] {n : ℕ}
    (P : Set (Ficarra43.Exponent n)) : Subalgebra K (MvPolynomial (Option (Fin n)) K) :=
  Algebra.adjoin K
    (Set.range (fun i : Fin n => MvPolynomial.X (some i)) ∪
      Ficarra43.HeightOneMonomial K '' Ficarra43.Facets P)

def Ficarra43.CohenMacaulay (R : Type*) [CommRing R] : Prop :=
  IsNoetherianRing R ∧
    ∀ (p : Ideal R) [p.IsPrime],
      (↑(IsLocalRing.depth (ModuleCat.of (Localization.AtPrime p) (Localization.AtPrime p))) :
        WithBot ENat) = ringKrullDim (Localization.AtPrime p)

/-- Ficarra, Question 4.3, arXiv:2312.13006v2, p. 7. -/
def wishpool_target_prop : Prop :=
  ∀ (K : Type*) [Field K] (n : ℕ) (P : Set (Ficarra43.Exponent n)),
    0 < n → Ficarra43.ComponentwiseDiscretePolymatroid P →
    IsIntegrallyClosed (Ficarra43.FullAlgebra K P) ∧
    IsIntegrallyClosed (Ficarra43.BaseAlgebra K P) ∧
    IsIntegrallyClosed (Ficarra43.ReesAlgebra K P) ∧
    Ficarra43.CohenMacaulay (Ficarra43.FullAlgebra K P) ∧
    Ficarra43.CohenMacaulay (Ficarra43.BaseAlgebra K P) ∧
    Ficarra43.CohenMacaulay (Ficarra43.ReesAlgebra K P)
