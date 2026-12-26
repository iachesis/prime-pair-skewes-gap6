import Gap6.Chunked.ChunkLeafSemantics

namespace Gap6.Chunked

set_option maxHeartbeats 10000000
set_option maxRecDepth 1000000

/-! Ordinary composition of leaf event streams.

    A chunk is a concatenation of ordered leaf streams.  This module proves
    the count/previous/last fold and the prefix-before recurrence without
    looking at generated chunk data or at the concrete production cursor. -/

structure EventSummary where
  count : ℕ
  previous : Option ℕ
  last : Option ℕ
  deriving DecidableEq, Repr

def emptyEventSummary : EventSummary :=
  { count := 0, previous := none, last := none }

def pushEventSummary (state : EventSummary) (event : ℕ) : EventSummary :=
  { count := state.count + 1
    previous := state.last
    last := some event }

def consumeEvents (state : EventSummary) : List ℕ → EventSummary
  | [] => state
  | event :: events => consumeEvents (pushEventSummary state event) events

theorem consumeEvents_append (state : EventSummary) (xs ys : List ℕ) :
    consumeEvents (consumeEvents state xs) ys =
      consumeEvents state (xs ++ ys) := by
  induction xs generalizing state with
  | nil => rfl
  | cons event xs ih =>
      simp only [consumeEvents, List.cons_append]
      exact ih (pushEventSummary state event)

theorem consumeEvents_count (state : EventSummary) (events : List ℕ) :
    (consumeEvents state events).count = state.count + events.length := by
  induction events generalizing state with
  | nil => rfl
  | cons event events ih =>
      simp only [consumeEvents, pushEventSummary]
      have h := ih (pushEventSummary state event)
      simp only [pushEventSummary, List.length_cons] at h ⊢
      omega

def composeEventLists (state : EventSummary) : List (List ℕ) → EventSummary
  | [] => state
  | events :: rest => composeEventLists (consumeEvents state events) rest

theorem composeEventLists_flatten (state : EventSummary)
    (eventLists : List (List ℕ)) :
    composeEventLists state eventLists =
      consumeEvents state eventLists.flatten := by
  induction eventLists generalizing state with
  | nil => rfl
  | cons events rest ih =>
      simp only [composeEventLists, List.flatten_cons]
      rw [ih]
      exact consumeEvents_append state events rest.flatten

theorem composeEventLists_count (state : EventSummary)
    (eventLists : List (List ℕ)) :
    (composeEventLists state eventLists).count =
      state.count + eventLists.flatten.length := by
  rw [composeEventLists_flatten]
  exact consumeEvents_count state eventLists.flatten

def prefixBeforeRows (start : ℕ) : List (List ℕ) → List ℕ
  | [] => []
  | events :: rest => start :: prefixBeforeRows (start + events.length) rest

def LeafPrefixRowsSemantic (start : ℕ)
    : List (List ℕ) → List PrefixLeafResult → Prop
  | [], [] => True
  | events :: eventLists, row :: rows =>
      row.prefixBefore = start ∧ row.eventCount = events.length ∧
        LeafPrefixRowsSemantic (start + events.length) eventLists rows
  | _, _ => False

theorem prefixBeforeRows_length (start : ℕ)
    (eventLists : List (List ℕ)) :
    (prefixBeforeRows start eventLists).length = eventLists.length := by
  induction eventLists generalizing start with
  | nil => rfl
  | cons events rest ih =>
      simp only [prefixBeforeRows, List.length_cons]
      rw [ih]

theorem leafPrefixRowsSemantic_count_aux
    {start : ℕ} {eventLists : List (List ℕ)}
    {rows : List PrefixLeafResult}
    (base : ℕ)
    (hrows : LeafPrefixRowsSemantic start eventLists rows) :
    rows.foldl (fun n row => n + row.eventCount) base =
      base + eventLists.flatten.length := by
  induction eventLists generalizing start rows base with
  | nil =>
      cases rows with
      | nil => rfl
      | cons row rows => simp [LeafPrefixRowsSemantic] at hrows
  | cons events eventLists ih =>
      cases rows with
      | nil => simp [LeafPrefixRowsSemantic] at hrows
      | cons row rows =>
          simp only [List.foldl]
          rcases hrows with ⟨_, hcount, htail⟩
          have hrest := ih (start := start + events.length)
            (rows := rows) (base := base + row.eventCount) htail
          simpa [List.flatten, hcount, Nat.add_assoc] using hrest

theorem leafPrefixRowsSemantic_count
    {start : ℕ} {eventLists : List (List ℕ)}
    {rows : List PrefixLeafResult}
    (hrows : LeafPrefixRowsSemantic start eventLists rows) :
    rows.foldl (fun n row => n + row.eventCount) 0 =
      eventLists.flatten.length := by
  simpa using leafPrefixRowsSemantic_count_aux (base := 0) hrows

theorem leafPrefixRowsSemantic_prefixes
    {start : ℕ} {eventLists : List (List ℕ)}
    {rows : List PrefixLeafResult}
    (hrows : LeafPrefixRowsSemantic start eventLists rows) :
    rows.map PrefixLeafResult.prefixBefore = prefixBeforeRows start eventLists := by
  induction eventLists generalizing start rows with
  | nil =>
      cases rows with
      | nil => rfl
      | cons row rows => simp [LeafPrefixRowsSemantic] at hrows
  | cons events eventLists ih =>
      cases rows with
      | nil => simp [LeafPrefixRowsSemantic] at hrows
      | cons row rows =>
          rcases hrows with ⟨hprefix, _, htail⟩
          simp only [List.map, prefixBeforeRows]
          rw [hprefix]
          exact congrArg (fun tail => start :: tail)
            (ih (start := start + events.length) htail)

theorem chunk_composition_summary
    (eventLists : List (List ℕ)) :
    let summary := composeEventLists emptyEventSummary eventLists
    summary.count = eventLists.flatten.length := by
  dsimp
  simpa [emptyEventSummary] using composeEventLists_count
    emptyEventSummary eventLists

theorem chunk_composition_rows
    {start : ℕ} {eventLists : List (List ℕ)}
    {rows : List PrefixLeafResult}
    (hrows : LeafPrefixRowsSemantic start eventLists rows) :
    rows.foldl (fun n row => n + row.eventCount) 0 =
      (composeEventLists emptyEventSummary eventLists).count := by
  rw [composeEventLists_count]
  simpa [emptyEventSummary] using leafPrefixRowsSemantic_count hrows

end Gap6.Chunked
