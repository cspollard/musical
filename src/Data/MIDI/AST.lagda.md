# MIDI AST

Types for Standard MIDI Files (SMF), using bounded 8-bit `Byte`s
(`val < 256`) rather than `Word64` so that 8-bit invariants are
enforced statically under `--safe`.

```agda
module Data.MIDI.AST where

open import Data.Nat using (ℕ; _<?_)
open import Data.Fin using (Fin)
open import Data.List using (List)
open import Relation.Nullary.Decidable using (True)

record Byte : Set where
  constructor byte
  field
    val      : ℕ
    {{bound}} : True (val <? 256)

open Byte public

Channel : Set
Channel = Fin 16

Data7 : Set
Data7 = Fin 128

data MidiEvent : Set where
  noteOff        : Channel → Data7 → Data7 → MidiEvent
  noteOn         : Channel → Data7 → Data7 → MidiEvent
  metaTempo      : ℕ → MidiEvent
  metaEndOfTrack : MidiEvent

record TrackEvent : Set where
  constructor _at_
  field
    delta : ℕ
    event : MidiEvent

open TrackEvent public

Track : Set
Track = List TrackEvent

record MidiFile : Set where
  constructor midiFile
  field
    format   : Fin 3
    division : ℕ
    tracks   : List Track

open MidiFile public
```
