import Gap6.Chunked.ChunkChecks

namespace Gap6.Chunked

open Gap6

set_option maxHeartbeats 10000000
set_option maxRecDepth 1000000

/-! Propositional meaning of the generated-data structural checkers. -/

def LeafModeSpec (node : BlockNode) : Prop :=
  match node.mode with
  | some LeafMode.analytic => True
  | some (LeafMode.direct p) => node.hi = node.lo + 1 ∧ p = node.lo
  | none => False

def AnalyticRowSpec (node : BlockNode) (row : AnalyticLeafData) : Prop :=
  row.nodeId = node.id ∧ row.lo = node.lo ∧ row.hi = node.hi ∧ row.lo < row.hi

def AnalyticSlotSpec (data : ChunkData) (node : BlockNode)
    (analyticIndex : ℕ) : Prop :=
  match node.mode with
  | some LeafMode.analytic =>
      analyticIndex < data.analytic.size ∧
        AnalyticRowSpec node data.analytic[analyticIndex]!
  | _ => True

def LeavesStructureFrom (data : ChunkData) (i cursor analyticIndex : ℕ) : Prop :=
  if h : i < data.leaves.size then
    let node := data.leaves[i]!
    node.id = i ∧ node.lo = cursor ∧ node.lo < node.hi ∧
      LeafModeSpec node ∧ AnalyticSlotSpec data node analyticIndex ∧
      LeavesStructureFrom data (i + 1) node.hi
        (nextAnalyticIndex node analyticIndex)
  else
    cursor = data.ownedHi ∧ analyticIndex = data.analytic.size
termination_by data.leaves.size - i
decreasing_by omega

def ExpectedRowsStructureFrom (data : ChunkData) (i cursor total : ℕ) : Prop :=
  if h : i < data.expected.size then
    if hleaves : i < data.leaves.size then
      let row := data.expected[i]'h
      let node := data.leaves[i]'hleaves
      row.lo = node.lo ∧ row.hi = node.hi ∧ row.lo = cursor ∧
        row.prefixBefore = total ∧
        ExpectedRowsStructureFrom data (i + 1) row.hi
          (total + row.eventCount)
    else False
  else
    i = data.expected.size ∧ i = data.leaves.size ∧
      cursor = data.ownedHi ∧ total = data.expectedEventCount
termination_by data.expected.size - i
decreasing_by omega

structure ChunkStructureSpec (data : ChunkData) : Prop where
  owned_nonempty : data.ownedLo < data.ownedHi
  right_halo : data.scanHi = data.ownedHi + 6
  prior_bounded : data.priorHi ≤ data.ownedHi
  leaves : LeavesStructureFrom data 0 data.ownedLo 0
  expected : ExpectedRowsStructureFrom data 0 data.ownedLo 0

theorem leafModeOK_eq_true_iff (node : BlockNode) :
    leafModeOK node = true ↔ LeafModeSpec node := by
  cases hmode : node.mode with
  | none => simp [leafModeOK, LeafModeSpec, hmode]
  | some mode =>
      cases mode <;> simp [leafModeOK, LeafModeSpec, hmode, Bool.and_eq_true]

theorem analyticRowOK_eq_true_iff (node : BlockNode) (row : AnalyticLeafData) :
    analyticRowOK node row = true ↔ AnalyticRowSpec node row := by
  simp [analyticRowOK, AnalyticRowSpec, Bool.and_eq_true]
  tauto

theorem analyticSlotOK_eq_true_iff (data : ChunkData) (node : BlockNode)
    (analyticIndex : ℕ) :
    analyticSlotOK data node analyticIndex = true ↔
      AnalyticSlotSpec data node analyticIndex := by
  cases hmode : node.mode with
  | none => simp [analyticSlotOK, AnalyticSlotSpec, hmode]
  | some mode =>
      cases mode with
      | direct p => simp [analyticSlotOK, AnalyticSlotSpec, hmode]
      | analytic =>
          by_cases hrow : analyticIndex < data.analytic.size
          · simp [analyticSlotOK, AnalyticSlotSpec, hmode, hrow,
              analyticRowOK_eq_true_iff]
          · simp [analyticSlotOK, AnalyticSlotSpec, hmode, hrow]

theorem leavesOKFrom_eq_true_iff (data : ChunkData) (i cursor analyticIndex : ℕ) :
    leavesOKFrom data i cursor analyticIndex = true ↔
      LeavesStructureFrom data i cursor analyticIndex := by
  rw [leavesOKFrom, LeavesStructureFrom]
  split
  case isTrue hi =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, leafModeOK_eq_true_iff,
      analyticSlotOK_eq_true_iff]
    rw [leavesOKFrom_eq_true_iff]
    tauto
  case isFalse hi =>
    simp only [Bool.and_eq_true, decide_eq_true_eq]
termination_by data.leaves.size - i
decreasing_by omega

theorem expectedRowsOKFrom_eq_true_iff (data : ChunkData) (i cursor total : ℕ) :
    expectedRowsOKFrom data i cursor total = true ↔
      ExpectedRowsStructureFrom data i cursor total := by
  rw [expectedRowsOKFrom, ExpectedRowsStructureFrom]
  split
  case isTrue hrow =>
    split
    case isTrue hleaf =>
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      rw [expectedRowsOKFrom_eq_true_iff]
      tauto
    case isFalse hleaf => simp
  case isFalse hrow =>
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    tauto
termination_by data.expected.size - i
decreasing_by omega

theorem leavesOK_eq_true_iff (data : ChunkData) :
    leavesOK data = true ↔ LeavesStructureFrom data 0 data.ownedLo 0 := by
  exact leavesOKFrom_eq_true_iff data 0 data.ownedLo 0

theorem expectedRowsOK_eq_true_iff (data : ChunkData) :
    expectedRowsOK data = true ↔
      ExpectedRowsStructureFrom data 0 data.ownedLo 0 := by
  exact expectedRowsOKFrom_eq_true_iff data 0 data.ownedLo 0

theorem chunkContractOK_sound (data : ChunkData)
    (h : chunkContractOK data = true) : ChunkStructureSpec data := by
  simp only [chunkContractOK, Bool.and_eq_true, decide_eq_true_eq,
    leavesOK_eq_true_iff, expectedRowsOK_eq_true_iff] at h
  rcases h with ⟨⟨⟨⟨howned, hscan⟩, hprior⟩, hleaves⟩, hexpected⟩
  exact ⟨howned, hscan, hprior, hleaves, hexpected⟩

theorem ChunkStructureSpec.leaves_nonempty
    {data : ChunkData} (hstructure : ChunkStructureSpec data) :
    0 < data.leaves.size := by
  by_contra hempty
  have hleaves := hstructure.leaves
  rw [LeavesStructureFrom, dif_neg (by omega)] at hleaves
  have howned := hstructure.owned_nonempty
  omega

end Gap6.Chunked
