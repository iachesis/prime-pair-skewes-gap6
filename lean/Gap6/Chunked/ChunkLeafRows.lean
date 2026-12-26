import Gap6.Chunked.ChunkLeafControlFuel
import Gap6.Chunked.ChunkLeafControlStream
import Gap6.Chunked.ChunkExactEmax

namespace Gap6.Chunked

open Gap6

set_option maxHeartbeats 10000000
set_option maxRecDepth 1000000

/-! Batched semantic rows and their equality with the actual leaf-control fold. -/

def semanticLeafRowsFrom (data : ChunkData) (events : List ℕ)
    (i analyticIndex prefixBefore : ℕ) : List PrefixLeafResult :=
  if h : i < data.leaves.size then
    let node := data.leaves[i]!
    let leafEvents := eventsBelow node.hi events
    let rest := eventsAtLeast node.hi events
    leafResultFromEvents node (referenceLeafSlope data node analyticIndex)
        prefixBefore leafEvents ::
      semanticLeafRowsFrom data rest (i + 1)
        (nextAnalyticIndex node analyticIndex)
        (prefixBefore + leafEvents.length)
  else []
termination_by data.leaves.size - i
decreasing_by omega

def LeafRowsSemanticFrom (data : ChunkData) (events : List ℕ)
    (i cursor analyticIndex prefixBefore : ℕ)
    (rows : List PrefixLeafResult) : Prop :=
  if h : i < data.leaves.size then
    let node := data.leaves[i]!
    let leafEvents := eventsBelow node.hi events
    let rest := eventsAtLeast node.hi events
    ∃ row tail,
      rows = row :: tail ∧
      LeafResultSemantic node (referenceLeafSlope data node analyticIndex)
        prefixBefore leafEvents row ∧
      LeafRowsSemanticFrom data rest (i + 1) node.hi
        (nextAnalyticIndex node analyticIndex)
        (prefixBefore + leafEvents.length) tail
  else rows = [] ∧ events = []
termination_by data.leaves.size - i
decreasing_by omega

theorem consumeLeafEvents_append (data : ChunkData) (state : LeafControlState)
    (left right : List ℕ) :
    consumeLeafEvents data (consumeLeafEvents data state left) right =
      consumeLeafEvents data state (left ++ right) := by
  induction left generalizing state with
  | nil => rfl
  | cons event left ih =>
      simp only [consumeLeafEvents, List.cons_append]
      exact ih (consumeLeafEvent data state event)

theorem semanticLeafRowsFrom_semantic
    (data : ChunkData) (events : List ℕ) (i cursor analyticIndex prefixBefore : ℕ)
    (hpartition : LeafEventPartitionFrom data events i cursor analyticIndex) :
    LeafRowsSemanticFrom data events i cursor analyticIndex prefixBefore
      (semanticLeafRowsFrom data events i analyticIndex prefixBefore) := by
  by_cases hindex : i < data.leaves.size
  · rw [LeafEventPartitionFrom, dif_pos hindex] at hpartition
    rw [semanticLeafRowsFrom, dif_pos hindex]
    rw [LeafRowsSemanticFrom, dif_pos hindex]
    refine ⟨leafResultFromEvents data.leaves[i]!
        (referenceLeafSlope data data.leaves[i]! analyticIndex) prefixBefore
        (eventsBelow data.leaves[i]!.hi events),
      semanticLeafRowsFrom data (eventsAtLeast data.leaves[i]!.hi events)
        (i + 1) (nextAnalyticIndex data.leaves[i]! analyticIndex)
        (prefixBefore + (eventsBelow data.leaves[i]!.hi events).length), rfl, ?_, ?_⟩
    · exact ⟨hpartition.1, rfl⟩
    · exact semanticLeafRowsFrom_semantic data
        (eventsAtLeast data.leaves[i]!.hi events) (i + 1)
        data.leaves[i]!.hi (nextAnalyticIndex data.leaves[i]! analyticIndex)
        (prefixBefore + (eventsBelow data.leaves[i]!.hi events).length)
        hpartition.2.2
  · rw [LeafEventPartitionFrom, dif_neg hindex] at hpartition
    rw [semanticLeafRowsFrom, dif_neg hindex]
    rw [LeafRowsSemanticFrom, dif_neg hindex]
    exact ⟨rfl, hpartition⟩
termination_by data.leaves.size - i
decreasing_by omega

theorem finishConsume_boundary
    (data : ChunkData) (i cursor analyticIndex prefixBefore : ℕ)
    (results : Array PrefixLeafResult) (row : PrefixLeafResult)
    (rest : List ℕ)
    (hrowHi : row.hi = data.leaves[i]!.hi)
    (hindex : i < data.leaves.size)
    (hnext : i + 1 < data.leaves.size)
    (hstructure : LeavesStructureFrom data i cursor analyticIndex)
    (hremaining : RemainingOwnedPairEvents data data.leaves[i]!.hi rest) :
    let afterCurrent : LeafControlState :=
      { eventCount := prefixBefore
        leafIndex := i
        analyticIndex := nextAnalyticIndex data.leaves[i]! analyticIndex
        current := row
        currentSlope := referenceLeafSlope data data.leaves[i]! analyticIndex
        results := results }
    let next : LeafControlState :=
      startLeafControl data prefixBefore (i + 1)
        (nextAnalyticIndex data.leaves[i]! analyticIndex) prefixBefore
        (results.push row)
    finishLeafControl data (consumeLeafEvents data afterCurrent rest) =
      finishLeafControl data (consumeLeafEvents data next rest) := by
  dsimp only
  rw [LeavesStructureFrom, dif_pos hindex] at hstructure
  let nextAnalytic := nextAnalyticIndex data.leaves[i]! analyticIndex
  let nextResults := results.push row
  let next := startLeafControl data prefixBefore (i + 1) nextAnalytic
    prefixBefore nextResults
  cases rest with
  | nil =>
      simp only [consumeLeafEvents]
      have hsize : data.leaves.size ≠ 0 := by omega
      have hroll : i + 1 < data.leaves.size := hnext
      have hleft : finishLeafControl data
          { eventCount := prefixBefore
            leafIndex := i
            analyticIndex := nextAnalytic
            current := row
            currentSlope := referenceLeafSlope data data.leaves[i]! analyticIndex
            results := results } =
          finishLeafAux data next (data.leaves.size - 1) := by
        rw [finishLeafControl, finishLeafAux, if_neg hsize, if_pos hroll]
      rw [hleft, finishLeafControl]
      exact finishLeafAux_start_fuel_eq data (i + 1) data.leaves[i]!.hi
        nextAnalytic prefixBefore prefixBefore nextResults
        (data.leaves.size - 1) data.leaves.size hnext
        hstructure.2.2.2.2.2 (by omega) (by omega)
  | cons event rest =>
      simp only [consumeLeafEvents]
      have heventData := hremaining.1 event (by simp)
      have hsize : data.leaves.size ≠ 0 := by omega
      let pending := startLeafControl data (prefixBefore + 1) (i + 1)
        nextAnalytic prefixBefore nextResults
      have hleftStep : consumeLeafEvent data
          { eventCount := prefixBefore
            leafIndex := i
            analyticIndex := nextAnalytic
            current := row
            currentSlope := referenceLeafSlope data data.leaves[i]! analyticIndex
            results := results } event =
          recordLeafEvent data pending event prefixBefore (data.leaves.size - 1) := by
        rw [consumeLeafEvent, recordLeafEvent, if_neg hsize]
        rw [if_pos (show i + 1 < data.leaves.size ∧ row.hi ≤ event by
          exact ⟨hnext, by
            omega⟩)]
      have hrightStep : consumeLeafEvent data next event =
          recordLeafEvent data pending event prefixBefore data.leaves.size := by
        rw [consumeLeafEvent]
        have hnextCount : next.eventCount = prefixBefore := by simp [next]
        rw [hnextCount]
        congr 1
        apply LeafControlState.ext <;> simp [next, pending, nextAnalytic, nextResults]
      rw [hleftStep, hrightStep]
      have hfuel := recordLeafEvent_start_fuel_eq data (i + 1)
        data.leaves[i]!.hi nextAnalytic (prefixBefore + 1) prefixBefore event
        nextResults (data.leaves.size - 1) data.leaves.size
        hstructure.2.2.2.2.2 heventData.1 heventData.2.1 (by omega) (by omega)
      rw [hfuel]

theorem leafControl_batch_rows
    (data : ChunkData) (events : List ℕ) (i cursor analyticIndex prefixBefore : ℕ)
    (results : Array PrefixLeafResult)
    (hindex : i < data.leaves.size)
    (hstructure : LeavesStructureFrom data i cursor analyticIndex)
    (hremaining : RemainingOwnedPairEvents data cursor events) :
    (finishLeafControl data
      (consumeLeafEvents data
        (startLeafControl data prefixBefore i analyticIndex prefixBefore results)
        events)).results.toList =
      results.toList ++
        semanticLeafRowsFrom data events i analyticIndex prefixBefore := by
  have hstructureFull := hstructure
  rw [LeavesStructureFrom, dif_pos hindex] at hstructure
  have hupper := leavesStructureFrom_cursor_le_ownedHi data (i + 1)
    data.leaves[i]!.hi (nextAnalyticIndex data.leaves[i]! analyticIndex)
    hstructure.2.2.2.2.2
  have hsplit := remainingOwnedPairEvents_split data data.leaves[i]! cursor events
    hstructure.2.1 hstructure.2.2.1 hupper hremaining
  let node := data.leaves[i]!
  let leafEvents := eventsBelow node.hi events
  let rest := eventsAtLeast node.hi events
  let slope := referenceLeafSlope data node analyticIndex
  let row := leafResultFromEvents node slope prefixBefore leafEvents
  let afterCurrent : LeafControlState :=
    { eventCount := prefixBefore + leafEvents.length
      leafIndex := i
      analyticIndex := nextAnalyticIndex node analyticIndex
      current := row
      currentSlope := slope
      results := results }
  have hlocal := consumeLeafEvents_current data
    (startLeafControl data prefixBefore i analyticIndex prefixBefore results)
    node leafEvents (by simpa using hindex) (by simp [node])
    (by simp [node, emptyLeafResult])
    (by
      intro event hevent
      exact (hsplit.1.1 event hevent).2.1)
  have hlocal' : consumeLeafEvents data
      (startLeafControl data prefixBefore i analyticIndex prefixBefore results)
      leafEvents = afterCurrent := by
    rw [hlocal]
    apply LeafControlState.ext <;>
      simp [afterCurrent, row, slope, node, leafResultFromEvents,
        pushLeafEvents_eq_fold]
  have hevents : events = leafEvents ++ rest := by
    simpa [leafEvents, rest, node] using hsplit.2.1
  have hrowHi : row.hi = data.leaves[i]!.hi := by
    have hsemantic : LeafResultSemantic node slope prefixBefore leafEvents row := by
      exact ⟨by simpa [node, leafEvents] using hsplit.1, rfl⟩
    simpa [node] using (leafResultSemantic_shape hsemantic).2.1
  have hconsume : consumeLeafEvents data
      (startLeafControl data prefixBefore i analyticIndex prefixBefore results) events =
      consumeLeafEvents data afterCurrent rest := by
    rw [hevents, ← consumeLeafEvents_append, hlocal']
  rw [hconsume]
  by_cases hnext : i + 1 < data.leaves.size
  · let nextPrefix := prefixBefore + leafEvents.length
    let nextResults := results.push row
    let next := startLeafControl data nextPrefix (i + 1)
      (nextAnalyticIndex node analyticIndex) nextPrefix nextResults
    have hboundary : finishLeafControl data
        (consumeLeafEvents data afterCurrent rest) =
        finishLeafControl data (consumeLeafEvents data next rest) := by
      apply finishConsume_boundary data i cursor analyticIndex nextPrefix results row rest
        hrowHi hindex hnext
      · exact hstructureFull
      · simpa [node, rest] using hsplit.2.2
    rw [hboundary]
    have htail := leafControl_batch_rows data rest (i + 1) node.hi
      (nextAnalyticIndex node analyticIndex) nextPrefix nextResults hnext
      (by simpa [node] using hstructure.2.2.2.2.2)
      (by simpa [node, rest] using hsplit.2.2)
    rw [htail]
    have href : semanticLeafRowsFrom data events i analyticIndex prefixBefore =
        row :: semanticLeafRowsFrom data rest (i + 1)
          (nextAnalyticIndex node analyticIndex) nextPrefix := by
      rw [semanticLeafRowsFrom]
      split
      · rfl
      · omega
    rw [href]
    simp [nextPrefix, nextResults, Array.toList_push, List.append_assoc]
  · have hrestEmpty : rest = [] := by
      have htailStructure := hstructure.2.2.2.2.2
      rw [LeavesStructureFrom, dif_neg hnext] at htailStructure
      have hrestRemaining : RemainingOwnedPairEvents data data.leaves[i]!.hi rest := by
        simpa [node, rest] using hsplit.2.2
      cases hrestEq : rest with
      | nil => rfl
      | cons event tail =>
          have hevent := hrestRemaining.1 event (by rw [hrestEq]; simp)
          omega
    rw [hrestEmpty]
    have hsize : data.leaves.size ≠ 0 := by omega
    have hlast : ¬ afterCurrent.leafIndex + 1 < data.leaves.size := by
      simp [afterCurrent]
      omega
    rw [consumeLeafEvents, finishLeafControl, finishLeafAux, if_neg hsize,
      if_neg hlast]
    rw [semanticLeafRowsFrom]
    split
    · simp only
      rw [semanticLeafRowsFrom]
      split
      · omega
      · simp [afterCurrent, row, node, slope, leafEvents, Array.toList_push]
    · omega
termination_by data.leaves.size - i
decreasing_by omega

structure ChunkLeafResultsSemantic (data : ChunkData) (events : List ℕ)
    (results : Array PrefixLeafResult) : Prop where
  partition : ChunkLeafPartition data events
  exact_rows :
    results.toList = semanticLeafRowsFrom data events 0 0 0
  row_semantics :
    LeafRowsSemanticFrom data events 0 data.ownedLo 0 0 results.toList

theorem runChunk_leafResults_semantic
    (data : ChunkData)
    (hstructure : ChunkStructureSpec data)
    (hbound : data.scanHi ≤ candidateUpper + 1) :
    let events := semanticOwnedEvents data
      (semanticRunPrimes data.ownedLo data.scanHi)
    ChunkLeafResultsSemantic data events (runChunk data).scan.results := by
  dsimp only
  let primes := semanticRunPrimes data.ownedLo data.scanHi
  let events := semanticOwnedEvents data primes
  have hlohi : data.ownedLo ≤ data.scanHi := by
    rw [hstructure.right_halo]
    have := hstructure.owned_nonempty
    omega
  have hstream : LocalPrimeStreamSpec data.ownedLo data.scanHi primes := by
    exact semanticRunPrimes_spec hlohi
  have hcomplete : CompleteOwnedPairEvents data events := by
    apply semanticOwnedEvents_complete data primes
    · rw [hstructure.right_halo]
    · exact hstream
  have hpartition := chunkLeafPartition_of_complete hstructure hcomplete
  have hnonempty : 0 < data.leaves.size := by
    by_contra hempty
    have hleaves := hstructure.leaves
    rw [LeavesStructureFrom, dif_neg (by omega)] at hleaves
    have := hstructure.owned_nonempty
    omega
  have hbatch := leafControl_batch_rows data events 0 data.ownedLo 0 0 #[]
    hnonempty hstructure.leaves (completeOwnedPairEvents_remaining hcomplete)
  have hactual := runChunk_results_eq_eventFold data hlohi hbound
  have hinitial : leafControl (initialScanState data) =
      startLeafControl data 0 0 0 0 #[] := by
    rw [initialScanState]
    rw [leafControl_startChunkLeafWithPairs]
    rfl
  rw [hinitial] at hactual
  have hrows : (runChunk data).scan.results.toList =
      semanticLeafRowsFrom data events 0 0 0 := by
    rw [hactual]
    simpa using hbatch
  exact ⟨hpartition, hrows,
    hrows ▸ semanticLeafRowsFrom_semantic data events 0 data.ownedLo 0 0
      hpartition.partition⟩

end Gap6.Chunked
