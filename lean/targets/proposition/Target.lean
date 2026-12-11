import Mathlib

private def elekCartanExponent (a : ℤ) : ℕ :=
  if a = 0 then 2 else if a = 1 then 3 else
  if a = 2 then 4 else if a = 3 then 6 else 0

private def elekCartanOrigin {S : Type} (M : CoxeterMatrix S) : Prop :=
  Finite S ∧ ∃ A : Matrix S S ℤ,
    (∀ i, A i i = 2) ∧
    (∀ i j, i ≠ j →
      A i j ≤ 0 ∧ (A i j = 0 ↔ A j i = 0) ∧
        M i j = elekCartanExponent (A i j * A j i))

private def elekRetained {S : Type} : List S → List Bool → List S
  | [], _ => []
  | _ :: _, [] => []
  | i :: Q, b :: mask =>
      if b then i :: elekRetained Q mask else elekRetained Q mask

private def elekPositionalProduct {S W : Type} [Group W] {M : CoxeterMatrix S}
    (cs : CoxeterSystem M W) (Q : List S) (mask : List Bool) : W :=
  cs.wordProd (elekRetained Q mask)

private def elekMaskFor {S W : Type} [Group W] {M : CoxeterMatrix S}
    (cs : CoxeterSystem M W) (Q : List S) (u : W) (mask : List Bool) : Prop :=
  mask.length = Q.length ∧ elekPositionalProduct cs Q mask = u

private def elekBruhatLE {S W : Type} [Group W] {M : CoxeterMatrix S}
    (cs : CoxeterSystem M W) (u w : W) : Prop :=
  ∃ Q : List S, cs.IsReduced Q ∧ cs.wordProd Q = w ∧
    ∃ mask : List Bool, elekMaskFor cs Q u mask

private def elekBruhatInterval {S W : Type} [Group W] {M : CoxeterMatrix S}
    (cs : CoxeterSystem M W) (v w : W) :=
  {u : W // elekBruhatLE cs v u ∧ elekBruhatLE cs u w}

private def elekIsHypercube {S W : Type} [Group W] {M : CoxeterMatrix S}
    (cs : CoxeterSystem M W) (v w : W) : Prop :=
  ∃ n : ℕ, ∃ f : elekBruhatInterval cs v w ≃ Finset (Fin n),
    ∀ x y, elekBruhatLE cs x.val y.val ↔ f x ⊆ f y

private def elekRightDescent {S W : Type} [Group W] {M : CoxeterMatrix S}
    (cs : CoxeterSystem M W) (x : W) (i : S) : Prop :=
  elekBruhatLE cs (x * cs.simple i) x ∧ x * cs.simple i ≠ x

def wishpool_target_prop : Prop :=
  ∀ (S : Type) (M : CoxeterMatrix S) (W : Type) [Group W]
    (cs : CoxeterSystem M W) (v w : W),
    elekCartanOrigin M → elekBruhatLE cs v w → elekIsHypercube cs v w →
      (∃ i : S, elekRightDescent cs w i ∧ ¬ elekRightDescent cs v i) ∨
      (∃ i : S, elekRightDescent cs w i ∧ elekRightDescent cs v i ∧
        ¬ elekBruhatLE cs v (w * cs.simple i))
