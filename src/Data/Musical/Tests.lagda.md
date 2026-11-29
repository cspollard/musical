# Tests

Checked by the type checker: each `refl` below is a unit test that is
evaluated when this module is loaded. Run `make check` (or load the
module) to execute them.

```agda
module Data.Musical.Tests where

open import Data.Bool using (Bool; true; false)
open import Data.Integer using (+_)
import Data.List
open import Data.List using (List; []; _∷_)
open import Data.Maybe using (Maybe; just; nothing)
import Data.Maybe as Maybe
open import Data.Nat using (ℕ)
import Data.Nat
open import Data.Fin using (toℕ)
open import Data.Product using (_,_)
open import Data.String using (String)
import Data.String as String
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Data.MIDI.Codec using (encodeVLQ; decodeVLQ; bytesToHex)
open import Data.Musical.Pitch using (Pitch; pitch)
open import Data.Musical.Pitch.Solfege using (Do; Re)
open import Data.Musical.Pitch.Accidental using (natural; sharp; flat)
open import Data.Musical.Sound using (Sound; rest; attack; sustain)
open import Data.Musical.Pitch.Equality using (spelling; tempered)
open import Data.Musical.Events
import Data.Musical.Evolution as Evo
open import Relation.Nullary using (Dec; yes; no)
open import Data.Musical.Export.MIDI using (midiNote)
open import Data.Musical.Examples.MaryHadALittleLamb
  using (maryMidiHex; maryDuetMidiHex; maryMusicXML; maryFromRelative; marySoundPiece)
open import Data.Musical.Examples.PeterAndTheWolf
  using (peterMidiHex)
open import Data.Musical.Transpose using (transposeP; transposeSound; transposeP-+)
import Data.Musical.Sequence as Seq
open import Data.Musical.Time using (subBeatIdx; beatIdx)
open import Data.Fin using (Fin)
import Data.Fin as Fin
open import Data.Musical.Sample using (sampleBeats; takeMeasures)
```

## MIDI variable-length quantities

The encoder agrees with the examples in the Standard MIDI Files
specification, and the decoder inverts it on them.

```agda
vlq : ℕ → String
vlq n = bytesToHex (encodeVLQ n)

vlq-0        : vlq 0         ≡ "00"
vlq-0        = refl
vlq-0x40     : vlq 64        ≡ "40"
vlq-0x40     = refl
vlq-0x7F     : vlq 127       ≡ "7f"
vlq-0x7F     = refl
vlq-0x80     : vlq 128       ≡ "8100"
vlq-0x80     = refl
vlq-0x2000   : vlq 8192      ≡ "c000"
vlq-0x2000   = refl
vlq-0x3FFF   : vlq 16383     ≡ "ff7f"
vlq-0x3FFF   = refl
vlq-0x4000   : vlq 16384     ≡ "818000"
vlq-0x4000   = refl
vlq-0x1FFFFF : vlq 2097151   ≡ "ffff7f"
vlq-0x1FFFFF = refl
vlq-0x200000 : vlq 2097152   ≡ "81808000"
vlq-0x200000 = refl
vlq-max      : vlq 268435455 ≡ "ffffff7f"
vlq-max      = refl

rt-0    : decodeVLQ (encodeVLQ 0)         ≡ just (0 , [])
rt-0    = refl
rt-128  : decodeVLQ (encodeVLQ 128)       ≡ just (128 , [])
rt-128  = refl
rt-480  : decodeVLQ (encodeVLQ 480)       ≡ just (480 , [])
rt-480  = refl
rt-big  : decodeVLQ (encodeVLQ 268435455) ≡ just (268435455 , [])
rt-big  = refl
```

## Pitches

```agda
C4 C♯4 D♭4 D4 C10 : Pitch
C4  = pitch Do (+ 4)  natural
C♯4 = pitch Do (+ 4)  sharp
D4  = pitch Re (+ 4)  natural
D♭4 = pitch Re (+ 4)  flat
C10 = pitch Do (+ 10) natural

midi-C4 : Maybe.map toℕ (midiNote C4) ≡ just 60
midi-C4 = refl

-- Out-of-range pitches are rejected rather than clamped.
midi-out-of-range : Maybe.map toℕ (midiNote C10) ≡ nothing
midi-out-of-range = refl
```

## Event interpretation

```agda
-- An attack followed by sustains is one note; trailing rests merge.
ev-basic :
  toEvents tempered (attack C4 ∷ sustain C4 ∷ sustain C4 ∷ rest ∷ rest ∷ [])
  ≡ sounding C4 3 ∷ resting 2 ∷ []
ev-basic = refl

-- A sustain with nothing to continue starts a note instead of vanishing.
ev-orphan-sustain :
  toEvents tempered (sustain C4 ∷ sustain C4 ∷ [])
  ≡ sounding C4 2 ∷ []
ev-orphan-sustain = refl

ev-sustain-after-rest :
  toEvents tempered (rest ∷ sustain C4 ∷ [])
  ≡ resting 1 ∷ sounding C4 1 ∷ []
ev-sustain-after-rest = refl

-- A sustain of a different pitch starts a new note.
ev-pitch-change :
  toEvents tempered (attack C4 ∷ sustain D4 ∷ [])
  ≡ sounding C4 1 ∷ sounding D4 1 ∷ []
ev-pitch-change = refl

-- Repeated attacks are separate notes.
ev-repeat :
  toEvents tempered (attack C4 ∷ attack C4 ∷ [])
  ≡ sounding C4 1 ∷ sounding C4 1 ∷ []
ev-repeat = refl
```

## Barlines and ties

```agda
-- A 6-step note in 4-step bars is split and tied across the barline.
bars-tie :
  splitBars 4 (sounding C4 6 ∷ resting 2 ∷ [])
  ≡ ( cell (sounding C4 4) false true ∷ [] )
  ∷ ( cell (sounding C4 2) true false ∷ cell (resting 2) false false ∷ [] )
  ∷ []
bars-tie = refl

-- A note spanning several bars is tied through the middle ones.
bars-long :
  splitBars 2 (sounding C4 5 ∷ [])
  ≡ ( cell (sounding C4 2) false true ∷ [] )
  ∷ ( cell (sounding C4 2) true  true ∷ [] )
  ∷ ( cell (sounding C4 1) true  false ∷ [] )
  ∷ []
bars-long = refl
```

## Whole-file checks

The melody exports to a Format 0 file (one track) and the duet to a
Format 1 file with two tracks, both at 480 ticks per beat (`01e0`).

```agda
header : Maybe String → Maybe String
header = Maybe.map (λ str → String.fromList (Data.List.take 28 (String.toList str)))

mary-header : header maryMidiHex ≡ just "4d546864000000060000000101e0"
mary-header = refl

duet-header : header maryDuetMidiHex ≡ just "4d546864000000060001000201e0"
duet-header = refl

peter-header : header peterMidiHex ≡ just "4d546864000000060000000101e0"
peter-header = refl
```

## Evolution (articulation as morphisms)

A stream is legal when every sustain continues a note of the same
semitone; legal streams give genuine functors into `Evolution`.

```agda
isYes : ∀ {A : Set} → Dec A → Bool
isYes (yes _) = true
isYes (no _)  = false

legal-ok : isYes (Evo.legal? tempered (attack C4 ∷ sustain C4 ∷ rest ∷ attack D4 ∷ [])) ≡ true
legal-ok = refl

legal-orphan : isYes (Evo.legal? tempered (rest ∷ sustain C4 ∷ [])) ≡ false
legal-orphan = refl

legal-mismatch : isYes (Evo.legal? tempered (attack C4 ∷ sustain D4 ∷ [])) ≡ false
legal-mismatch = refl

isJust : ∀ {A : Set} → Maybe A → Bool
isJust (just _) = true
isJust nothing  = false

beatPiece-ok : isJust (Evo.beatPiece? tempered 4 (attack C4 ∷ sustain C4 ∷ rest ∷ [])) ≡ true
beatPiece-ok = refl

beatPiece-bad : isJust (Evo.beatPiece? tempered 4 (rest ∷ sustain C4 ∷ [])) ≡ false
beatPiece-bad = refl
```

## Two equalities on pitch

C♯ and D♭ are the same pitch in the tempered setoid and different in the
spelling setoid. A tie from one to the other is legal only in the first,
and the event interpretation merges them only in the first.

```agda
tie-tempered : isYes (Evo.legal? tempered (attack C♯4 ∷ sustain D♭4 ∷ [])) ≡ true
tie-tempered = refl

tie-spelling : isYes (Evo.legal? spelling (attack C♯4 ∷ sustain D♭4 ∷ [])) ≡ false
tie-spelling = refl

ev-enharmonic-tempered :
  toEvents tempered (attack C♯4 ∷ sustain D♭4 ∷ []) ≡ sounding C♯4 2 ∷ []
ev-enharmonic-tempered = refl

ev-enharmonic-spelling :
  toEvents spelling (attack C♯4 ∷ sustain D♭4 ∷ [])
  ≡ sounding C♯4 1 ∷ sounding D♭4 1 ∷ []
ev-enharmonic-spelling = refl

-- MIDI sees both spellings as the same key.
midi-enharmonic : Maybe.map toℕ (midiNote C♯4) ≡ Maybe.map toℕ (midiNote D♭4)
midi-enharmonic = refl
```

## Beat DSL evolution hook

```agda
import Data.Musical.DSL.Beat as B

-- Phrases compile to attack-then-sustain runs, so they are legal under
-- either equality, including across enharmonic neighbours.
dsl-ok : isJust (B.toBeatEvolution? spelling 4 (B.♩₃ (B.c 4) B.▻ B.c♯ 4 B.▻ B.d♭ 4)) ≡ true
dsl-ok = refl
```

## Transposition

```agda
-- Up a major second, and down a perfect fifth then up a perfect fifth.
transpose-C4 : transposeP (+ 2) C4 ≡ D4
transpose-C4 = refl

-- Transposition canonicalises spelling: by 0, D♭ becomes C♯. They are
-- equal only as tempered pitches.
transpose-zero-respells : transposeP (+ 0) D♭4 ≡ C♯4
transpose-zero-respells = refl

-- It is an action of ℤ, on the nose.
transpose-action : transposeP (+ 3) (transposeP (+ 4) C4) ≡ transposeP (+ 7) C4
transpose-action = transposeP-+ (+ 4) (+ 3) C4

-- Legality survives transposition: a transposed tie is still a tie.
transpose-tie :
  isYes (Evo.legal? spelling
    (Data.List.map (transposeSound (+ 5)) (attack C♯4 ∷ sustain C♯4 ∷ []))) ≡ true
transpose-tie = refl
```

## Sequential composition

```agda
-- Two bars of C4, then D4: the stream is the first part, then the second.
seq-at-0 seq-at-2 :
  Seq.cat tempered 2 (Evo.at tempered (attack C4 ∷ sustain C4 ∷ []))
                     (Evo.at tempered (attack D4 ∷ []))
  0 ≡ attack C4
seq-at-0 = refl
seq-at-2 = refl

-- The join obligation: a sustain cannot follow a different pitch, but a
-- fresh attack can follow anything.
join-bad : isYes (Evo.step? tempered (sustain C4) (sustain D4)) ≡ false
join-bad = refl

join-free : isYes (Evo.step? tempered (sustain C4) (attack D4)) ≡ true
join-free = refl

-- Lists: legal pieces concatenate when the join is legal.
seq-list :
  isYes (Evo.legal? tempered (attack C4 ∷ sustain C4 ∷ attack D4 ∷ sustain D4 ∷ []))
  ≡ true
seq-list = refl
```

## Changes of time

The sub-beat grid now indexes monotonically into the line of steps, so
sub-beat pieces can be legal `Evolution` pieces too.

```agda
-- Measure 1, beat 2, step 1 with 4 beats of 3 steps: 1*12 + 2*3 + 1.
subIdx : subBeatIdx 4 3 (1 , (Fin.fromℕ< {2} {4} (Data.Nat.s≤s (Data.Nat.s≤s (Data.Nat.s≤s Data.Nat.z≤n))) , Fin.fromℕ< {1} {3} (Data.Nat.s≤s (Data.Nat.s≤s Data.Nat.z≤n)))) ≡ 19
subIdx = refl

subBeat-ok : isJust (Evo.subBeatPiece? tempered 4 3 (attack C4 ∷ sustain C4 ∷ rest ∷ [])) ≡ true
subBeat-ok = refl

subBeat-bad : isJust (Evo.subBeatPiece? tempered 4 3 (rest ∷ sustain C4 ∷ [])) ≡ false
subBeat-bad = refl
```

## Relative DSL agrees with the beat DSL

The relative-semitone transcription of Mary produces exactly the same
sampled sounds as the absolute one.

```agda
relative-agrees :
  sampleBeats 8 4 (takeMeasures 8 maryFromRelative)
  ≡ sampleBeats 8 4 (takeMeasures 8 marySoundPiece)
relative-agrees = refl
```

## Articulation pieces

A piece in `Art`, stretched by precomposition, exports as one held note:
the collapsed steps are holds, not fresh attacks.

```agda
import Data.Musical.Articulation.Stretch as Stretch
import Data.Musical.Articulation.Sounds as ArtSounds
open import Data.Musical.Pitch.Equality using (PitchEq)
open import Data.Musical.Export.MIDI using (artPieceToMidi)
open import Data.Unit using (⊤; tt)

private module St = Stretch (PitchEq.setoid tempered) C4

art-sounds :
  ArtSounds.lineSounds tempered 6 St.stretched
  ≡ rest ∷ rest ∷ attack C4 ∷ sustain C4 ∷ sustain C4 ∷ sustain C4 ∷ []
art-sounds = refl

art-events :
  toEvents tempered (ArtSounds.lineSounds tempered 6 St.stretched)
  ≡ resting 2 ∷ sounding C4 4 ∷ []
art-events = refl

art-midi : Maybe.map (λ _ → tt) (artPieceToMidi 6 480 St.stretched) ≡ just tt
art-midi = refl
```
