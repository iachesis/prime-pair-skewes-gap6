import Gap6.Execution.Types

namespace Gap6

def wheelModulus : Nat := 210

def wheelResidues : Array Nat :=
  #[1, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
    53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103,
    107, 109, 113, 121, 127, 131, 137, 139, 143, 149, 151, 157,
    163, 167, 169, 173, 179, 181, 187, 191, 193, 197, 199, 209]

def residueRank (r : Nat) : Nat :=
  match r with
  | 1 => 0
  | 11 => 1
  | 13 => 2
  | 17 => 3
  | 19 => 4
  | 23 => 5
  | 29 => 6
  | 31 => 7
  | 37 => 8
  | 41 => 9
  | 43 => 10
  | 47 => 11
  | 53 => 12
  | 59 => 13
  | 61 => 14
  | 67 => 15
  | 71 => 16
  | 73 => 17
  | 79 => 18
  | 83 => 19
  | 89 => 20
  | 97 => 21
  | 101 => 22
  | 103 => 23
  | 107 => 24
  | 109 => 25
  | 113 => 26
  | 121 => 27
  | 127 => 28
  | 131 => 29
  | 137 => 30
  | 139 => 31
  | 143 => 32
  | 149 => 33
  | 151 => 34
  | 157 => 35
  | 163 => 36
  | 167 => 37
  | 169 => 38
  | 173 => 39
  | 179 => 40
  | 181 => 41
  | 187 => 42
  | 191 => 43
  | 193 => 44
  | 197 => 45
  | 199 => 46
  | 209 => 47
  | _ => 48

def isWheelResidue (r : Nat) : Bool := decide (residueRank r < 48)

def globalSlot (n : Nat) : Nat :=
  (n / wheelModulus) * 48 + residueRank (n % wheelModulus)

def firstWheelAtOrAfter (n : Nat) : Nat :=
  let q := n / wheelModulus
  let r := n % wheelModulus
  let rec seek (i : Nat) : Nat :=
    if h : i < 48 then
      let rr := wheelResidues[i]!
      if r ≤ rr then q * wheelModulus + rr else seek (i + 1)
    else (q + 1) * wheelModulus + wheelResidues[0]!
  seek 0

def lastWheelBefore (n : Nat) : Nat :=
  if n ≤ 8 then 0 else
    let q := (n - 1) / wheelModulus
    let r := (n - 1) % wheelModulus
    let rec seek (i : Nat) : Nat :=
      if h : i < 48 then
        let j := 47 - i
        let rr := wheelResidues[j]!
        if rr ≤ r then q * wheelModulus + rr else seek (i + 1)
      else if q = 0 then 0 else (q - 1) * wheelModulus + wheelResidues[47]!
    seek 0

def firstSlotAtOrAfter (lo : Nat) : Nat := globalSlot (firstWheelAtOrAfter (max lo 8))

def slotCount (lo hi : Nat) : Nat :=
  if lo ≥ hi then 0
  else
    let first := firstWheelAtOrAfter (max lo 8)
    let last := lastWheelBefore hi
    if last < first then 0 else globalSlot last + 1 - globalSlot first

def localSlot (lo n : Nat) : Nat := globalSlot n - firstSlotAtOrAfter lo

def emptyFlags (lo hi : Nat) : ByteArray :=
  ByteArray.mk (Array.replicate (slotCount lo hi) 1)

def flagValue (flags : ByteArray) (i : Nat) : UInt8 := flags.get! i

def flagSet (flags : ByteArray) (i : Nat) : ByteArray := flags.set! i 0

structure StrikeCursor where
  q : Nat
  residue : Nat
  next : Nat
  deriving DecidableEq, Repr, Inhabited

structure StrikeState where
  cursors : Array StrikeCursor
  deriving DecidableEq, Repr

def modPow (base exponent modulus : Nat) : Nat :=
  let rec loop (b e acc : Nat) : Nat :=
    match e with
    | 0 => acc
    | e + 1 =>
      let acc' := if (e + 1) % 2 = 1 then (acc * b) % modulus else acc
      loop ((b * b) % modulus) ((e + 1) / 2) acc'
  if modulus ≤ 1 then 0 else loop (base % modulus) exponent 1

def inv210 (q : Nat) : Nat := modPow (210 % q) (q - 2) q

def crtFirst (q r : Nat) : Nat :=
  r + 210 * (((q - r % q) % q * inv210 q) % q)

def firstAtLeast (start period lower : Nat) : Nat :=
  if start ≥ lower then start
  else start + ((lower - start + period - 1) / period) * period

def strikeCount (next hi period : Nat) : Nat :=
  if next ≥ hi then 0 else (hi - 1 - next) / period + 1

def markProgression (flags : ByteArray) (lo hi q next : Nat) : ByteArray :=
  let period := 210 * q
  let count := strikeCount next hi period
  let rec loop (flags : ByteArray) (n count : Nat) : ByteArray :=
    match count with
    | 0 => flags
    | count + 1 =>
      loop (flagSet flags (localSlot lo n)) (n + period) count
  loop flags next count

def initialCursor (q r : Nat) : StrikeCursor :=
  { q := q
    residue := r
    next := firstAtLeast (crtFirst q r) (210 * q) (q * q) }

def appendPrimeCursors (cursors : Array StrikeCursor) (q : Nat) : Array StrikeCursor :=
  let rec loop (i : Nat) (cursors : Array StrikeCursor) : Array StrikeCursor :=
    if h : i < 48 then
      loop (i + 1) (cursors.push (initialCursor q wheelResidues[i]!))
    else cursors
  loop 0 cursors

def strikeStateFromPrimes (primes : List Nat) : StrikeState :=
  { cursors := primes.foldl
      (fun cursors q => if 7 < q then appendPrimeCursors cursors q else cursors) #[] }

def strikeCursorStep (flags : ByteArray) (lo hi : Nat) (cursor : StrikeCursor) :
    ByteArray × StrikeCursor :=
  let period := 210 * cursor.q
  let start := firstAtLeast cursor.next period lo
  let count := strikeCount start hi period
  (markProgression flags lo hi cursor.q start,
    { cursor with next := start + count * period })

def strikeStateStep (lo hi : Nat) (state : StrikeState) : ByteArray × StrikeState :=
  let rec loop (i : Nat) (flags : ByteArray) (cursors : Array StrikeCursor) :
      ByteArray × Array StrikeCursor :=
    if h : i < cursors.size then
      let cursor := cursors[i]!
      let (flags, cursor) := strikeCursorStep flags lo hi cursor
      loop (i + 1) flags (cursors.set! i cursor)
    else (flags, cursors)
  let (flags, cursors) := loop 0 (emptyFlags lo hi) state.cursors
  (flags, { cursors := cursors })

structure SieveOutput where
  flags : ByteArray
  nextState : StrikeState

def sieveSupersegment (lo hi : Nat) (state : StrikeState) : SieveOutput :=
  let (flags, nextState) := strikeStateStep lo hi state
  { flags := flags, nextState := nextState }

structure PairScanState where
  previousPrimes : Array Nat
  eventCount : Nat
  previousEvent : Option Nat
  lastEvent : Option Nat
  deriving DecidableEq, Repr

def emptyPairScanState : PairScanState :=
  { previousPrimes := #[]
    eventCount := 0
    previousEvent := none
    lastEvent := none }

end Gap6
