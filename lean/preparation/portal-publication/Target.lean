import Mathlib

/-- Pairs of columns joined across two consecutive rows. -/
def Hardin229683.between : Finset (Fin 6 × Fin 6) :=
  Finset.univ.filter fun e =>
    e.2.val = e.1.val + 1 ∨ e.1.val = e.2.val + 1

def Hardin229683.bondCount (r s : Fin 6 → Fin 3) : ℕ :=
  (Hardin229683.between.filter fun e => r e.1 = s e.2).card

/-- Count monochromatic bonds across successive pairs of rows. -/
def Hardin229683.tailDefects : (Fin 6 → Fin 3) → List (Fin 6 → Fin 3) → ℕ
  | _, [] => 0
  | r, s :: rows => Hardin229683.bondCount r s + Hardin229683.tailDefects s rows

def Hardin229683.defects : List (Fin 6 → Fin 3) → ℕ
  | [] => 0
  | r :: rows => Hardin229683.tailDefects r rows

/-- Every smaller colour has appeared earlier in row-major order. -/
def Hardin229683.canonical {n : ℕ} (f : Fin n × Fin 6 → Fin 3) : Prop :=
  let rowMajor : LinearOrder (Fin n × Fin 6) :=
    LinearOrder.lift' finProdFinEquiv finProdFinEquiv.injective
  ∀ p (colour : Fin 3), colour < f p →
    ∃ q, @LT.lt _ rowMajor.toLT q p ∧ f q = colour

noncomputable def Hardin229683.count (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun f : Fin n × Fin 6 → Fin 3 =>
    Hardin229683.defects (List.ofFn fun i j => f (i, j)) = 2 ∧
      Hardin229683.canonical f).card

/-- OEIS A229683 at the index t + 21. -/
def wishpool_target_prop : Prop :=
  ∀ t : ℕ,
    (Hardin229683.count (t + 21) : ℤ) =
      75 * Hardin229683.count (t + 20)
      - 2010 * Hardin229683.count (t + 19)
      + 19486 * Hardin229683.count (t + 18)
      + 60075 * Hardin229683.count (t + 17)
      - 2206575 * Hardin229683.count (t + 16)
      + 7404210 * Hardin229683.count (t + 15)
      + 70536825 * Hardin229683.count (t + 14)
      - 435322350 * Hardin229683.count (t + 13)
      - 601275555 * Hardin229683.count (t + 12)
      + 8082823950 * Hardin229683.count (t + 11)
      - 6257717775 * Hardin229683.count (t + 10)
      - 54520532190 * Hardin229683.count (t + 9)
      + 92909172825 * Hardin229683.count (t + 8)
      + 132368667075 * Hardin229683.count (t + 7)
      - 366499782594 * Hardin229683.count (t + 6)
      + 470715894135 * Hardin229683.count (t + 4)
      - 282429536481 * Hardin229683.count (t + 3)
