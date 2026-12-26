import Gap6.Chunked.ChunkStructureSoundness
import Gap6.Chunked.ChunkEventFacts

namespace Gap6.Chunked

open Gap6

set_option maxHeartbeats 10000000
set_option maxRecDepth 1000000

/-! Ordered splitting of the complete owned event stream across checked leaves. -/

def eventsBelow (upper : ℕ) (events : List ℕ) : List ℕ :=
  events.filter (fun q => q < upper)

def eventsAtLeast (lower : ℕ) (events : List ℕ) : List ℕ :=
  events.filter (fun q => lower ≤ q)

theorem ordered_threshold_partition (upper : ℕ) {events : List ℕ}
    (hordered : List.Pairwise (· < ·) events) :
    eventsBelow upper events ++ eventsAtLeast upper events = events := by
  induction events with
  | nil => rfl
  | cons event events ih =>
      have htail := (List.pairwise_cons.mp hordered).2
      by_cases hevent : event < upper
      · calc
          eventsBelow upper (event :: events) ++
              eventsAtLeast upper (event :: events) =
              event :: (eventsBelow upper events ++ eventsAtLeast upper events) := by
                simp [eventsBelow, eventsAtLeast, hevent]
          _ = event :: events := congrArg (event :: ·) (ih htail)
      · have hall : ∀ q ∈ events, upper ≤ q := by
          intro q hq
          have heventq : event < q := (List.pairwise_cons.mp hordered).1 q hq
          omega
        have hbelow : eventsBelow upper (event :: events) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro q hq
          simp only [decide_eq_true_eq]
          simp only [List.mem_cons] at hq
          rcases hq with hq | hq
          · rw [hq]
            exact hevent
          · exact Nat.not_lt_of_ge (hall q hq)
        have hatLeast : eventsAtLeast upper (event :: events) = event :: events := by
          apply List.filter_eq_self.mpr
          intro q hq
          simp only [decide_eq_true_eq]
          simp only [List.mem_cons] at hq
          rcases hq with hq | hq
          · rw [hq]
            exact Nat.le_of_not_gt hevent
          · exact hall q hq
        rw [hbelow, hatLeast]
        rfl

def RemainingOwnedPairEvents (data : ChunkData) (cursor : ℕ)
    (events : List ℕ) : Prop :=
  (∀ q, q ∈ events → cursor ≤ q ∧ q < data.ownedHi ∧ Pair 6 q) ∧
  (∀ q, cursor ≤ q → q < data.ownedHi → Pair 6 q → q ∈ events) ∧
  List.Pairwise (· < ·) events

theorem completeOwnedPairEvents_remaining
    {data : ChunkData} {events : List ℕ}
    (hcomplete : CompleteOwnedPairEvents data events) :
    RemainingOwnedPairEvents data data.ownedLo events := hcomplete

theorem leavesStructureFrom_cursor_le_ownedHi
    (data : ChunkData) (i cursor analyticIndex : ℕ)
    (hstructure : LeavesStructureFrom data i cursor analyticIndex) :
    cursor ≤ data.ownedHi := by
  rw [LeavesStructureFrom] at hstructure
  split at hstructure
  case isTrue hi =>
    have htail := leavesStructureFrom_cursor_le_ownedHi data (i + 1)
      data.leaves[i]!.hi (nextAnalyticIndex data.leaves[i]! analyticIndex)
      hstructure.2.2.2.2.2
    omega
  case isFalse hi => exact hstructure.1.le
termination_by data.leaves.size - i
decreasing_by omega

theorem remainingOwnedPairEvents_split
    (data : ChunkData) (node : BlockNode) (cursor : ℕ) (events : List ℕ)
    (hnodeLo : node.lo = cursor)
    (hnodeRange : node.lo < node.hi)
    (hupper : node.hi ≤ data.ownedHi)
    (hremaining : RemainingOwnedPairEvents data cursor events) :
    LeafEventsFor node (eventsBelow node.hi events) ∧
      events = eventsBelow node.hi events ++ eventsAtLeast node.hi events ∧
      RemainingOwnedPairEvents data node.hi (eventsAtLeast node.hi events) := by
  have hlocal : LeafEventsFor node (eventsBelow node.hi events) := by
    constructor
    · intro q hq
      have hfilter := List.mem_filter.mp hq
      have horiginal := hremaining.1 q hfilter.1
      have hqhi : q < node.hi := by simpa using hfilter.2
      exact ⟨by omega, hqhi, horiginal.2.2⟩
    constructor
    · intro q hqlo hqhi hpair
      apply List.mem_filter.mpr
      refine ⟨hremaining.2.1 q (by omega) (lt_of_lt_of_le hqhi hupper) hpair, ?_⟩
      simpa using hqhi
    · exact hremaining.2.2.filter _
  have hrest : RemainingOwnedPairEvents data node.hi
      (eventsAtLeast node.hi events) := by
    constructor
    · intro q hq
      have hfilter := List.mem_filter.mp hq
      have horiginal := hremaining.1 q hfilter.1
      exact ⟨by simpa using hfilter.2, horiginal.2.1, horiginal.2.2⟩
    constructor
    · intro q hqlo hqhi hpair
      apply List.mem_filter.mpr
      exact ⟨hremaining.2.1 q (by omega) hqhi hpair, by simpa using hqlo⟩
    · exact hremaining.2.2.filter _
  exact ⟨hlocal, (ordered_threshold_partition node.hi hremaining.2.2).symm,
    hrest⟩

def LeafEventPartitionFrom (data : ChunkData) (events : List ℕ)
    (i cursor analyticIndex : ℕ) : Prop :=
  if h : i < data.leaves.size then
    let node := data.leaves[i]!
    let leafEvents := eventsBelow node.hi events
    let rest := eventsAtLeast node.hi events
    LeafEventsFor node leafEvents ∧ events = leafEvents ++ rest ∧
      LeafEventPartitionFrom data rest (i + 1) node.hi
        (nextAnalyticIndex node analyticIndex)
  else events = []
termination_by data.leaves.size - i
decreasing_by omega

def partitionEventListsFrom (data : ChunkData) (events : List ℕ)
    (i : ℕ) : List (List ℕ) :=
  if h : i < data.leaves.size then
    let node := data.leaves[i]!
    let leafEvents := eventsBelow node.hi events
    let rest := eventsAtLeast node.hi events
    leafEvents :: partitionEventListsFrom data rest (i + 1)
  else []
termination_by data.leaves.size - i
decreasing_by omega

theorem leavesStructure_partition
    (data : ChunkData) (events : List ℕ) (i cursor analyticIndex : ℕ)
    (hstructure : LeavesStructureFrom data i cursor analyticIndex)
    (hremaining : RemainingOwnedPairEvents data cursor events) :
    LeafEventPartitionFrom data events i cursor analyticIndex := by
  by_cases hi : i < data.leaves.size
  · rw [LeavesStructureFrom, dif_pos hi] at hstructure
    rw [LeafEventPartitionFrom, dif_pos hi]
    have hupper := leavesStructureFrom_cursor_le_ownedHi data (i + 1)
      data.leaves[i]!.hi (nextAnalyticIndex data.leaves[i]! analyticIndex)
      hstructure.2.2.2.2.2
    have hsplit := remainingOwnedPairEvents_split data data.leaves[i]! cursor events
      hstructure.2.1 hstructure.2.2.1 hupper hremaining
    exact ⟨hsplit.1, hsplit.2.1,
      leavesStructure_partition data (eventsAtLeast data.leaves[i]!.hi events)
        (i + 1) data.leaves[i]!.hi
        (nextAnalyticIndex data.leaves[i]! analyticIndex)
        hstructure.2.2.2.2.2 hsplit.2.2⟩
  · rw [LeavesStructureFrom, dif_neg hi] at hstructure
    rw [LeafEventPartitionFrom, dif_neg hi]
    have hcursor : cursor = data.ownedHi := hstructure.1
    cases events with
    | nil => rfl
    | cons q qs =>
        have hq := hremaining.1 q (by simp)
        omega
termination_by data.leaves.size - i
decreasing_by omega

theorem leafEventPartition_flatten
    (data : ChunkData) (events : List ℕ) (i cursor analyticIndex : ℕ)
    (hpartition : LeafEventPartitionFrom data events i cursor analyticIndex) :
    (partitionEventListsFrom data events i).flatten = events := by
  by_cases hi : i < data.leaves.size
  · rw [LeafEventPartitionFrom, dif_pos hi] at hpartition
    rw [partitionEventListsFrom, dif_pos hi]
    simp only [List.flatten_cons]
    rw [leafEventPartition_flatten data
      (eventsAtLeast data.leaves[i]!.hi events) (i + 1)
      data.leaves[i]!.hi (nextAnalyticIndex data.leaves[i]! analyticIndex)
      hpartition.2.2]
    exact hpartition.2.1.symm
  · rw [LeafEventPartitionFrom, dif_neg hi] at hpartition
    rw [partitionEventListsFrom, dif_neg hi]
    simpa [hpartition]
termination_by data.leaves.size - i
decreasing_by omega

structure ChunkLeafPartition (data : ChunkData) (events : List ℕ) : Prop where
  partition : LeafEventPartitionFrom data events 0 data.ownedLo 0
  complete_coverage :
    (partitionEventListsFrom data events 0).flatten = events

theorem chunkLeafPartition_of_complete
    {data : ChunkData} {events : List ℕ}
    (hstructure : ChunkStructureSpec data)
    (hcomplete : CompleteOwnedPairEvents data events) :
    ChunkLeafPartition data events := by
  have hpartition := leavesStructure_partition data events 0 data.ownedLo 0
    hstructure.leaves (completeOwnedPairEvents_remaining hcomplete)
  exact ⟨hpartition, leafEventPartition_flatten data events 0 data.ownedLo 0 hpartition⟩

end Gap6.Chunked
