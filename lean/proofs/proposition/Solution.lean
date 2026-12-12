-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.StatisticalMechanics.Potts.DiagonalStripDefects.HardinA229683Strip

open D5.S3.StatisticalMechanics.Potts.DiagonalStripDefects
open D5.S3.StatisticalMechanics.Potts.StripDefects.DefectTransfer
  (bondDefects tailDefects defects)
open D5.S3.StatisticalMechanics.Potts.StripDefects.HardinA229637RowColumn (betw)
open D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233177Canonical (Canonical)

private theorem hardinBondCount_eq (r s : Fin 6 → Fin 3) :
    Hardin229683.bondCount r s = bondDefects (betw 6) r s := rfl

private theorem hardinTailDefects_eq (r : Fin 6 → Fin 3) (rows : List (Fin 6 → Fin 3)) :
    Hardin229683.tailDefects r rows = tailDefects ∅ (betw 6) r rows := by
  induction rows generalizing r with
  | nil => rfl
  | cons s rows ih =>
      have h : bondDefects (∅ : Finset (Fin 6 × Fin 6)) s s = 0 := by
        simp [bondDefects]
      simp only [Hardin229683.tailDefects, tailDefects, hardinBondCount_eq, h, Nat.add_zero, ih]

private theorem hardinDefects_eq (rows : List (Fin 6 → Fin 3)) :
    Hardin229683.defects rows = defects ∅ (betw 6) rows := by
  cases rows with
  | nil => rfl
  | cons r rows =>
      have h : bondDefects (∅ : Finset (Fin 6 × Fin 6)) r r = 0 := by
        simp [bondDefects]
      simp only [Hardin229683.defects, defects, hardinTailDefects_eq, h, Nat.zero_add]

private theorem hardinCanonical_iff {n : ℕ} (f : Fin n × Fin 6 → Fin 3) :
    Hardin229683.canonical f ↔
      @Canonical (Fin n × Fin 6)
        (LinearOrder.lift' finProdFinEquiv finProdFinEquiv.injective).toLT 3 f := by
  simp only [Hardin229683.canonical, Canonical, Fin.lt_def, Fin.ext_iff] <;> grind

private theorem hardinCount_eq (n : ℕ) : Hardin229683.count n = HardinA229683Strip.a n := by
  classical
  unfold Hardin229683.count HardinA229683Strip.a
  apply congrArg Finset.card
  apply Finset.ext
  intro f
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine and_congr ?_ (hardinCanonical_iff f)
  rw [hardinDefects_eq]

theorem wishpool_solution : wishpool_target_prop := by
  intro t
  simpa only [hardinCount_eq] using HardinA229683Strip.result t
