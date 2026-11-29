# Example: Peter's Theme (Peter and the Wolf)

Encodes Peter's theme from Sergei Prokofiev's *Peter and the Wolf*,
Op. 67 (C major, 4/4 time, pickup + 8 measures) using the subdivided
beat DSL (`Data.Musical.DSL.SubBeat`) and exports it to MusicXML and
MIDI.

```agda
module Data.Musical.Examples.PeterAndTheWolf where

open import Data.Integer using (+_)
open import Data.List using ([]; _∷_)
import Data.Maybe
open import Data.Maybe using (Maybe)
open import Data.Nat using (NonZero)
open import Data.String using (String)
open import Data.Unit using (tt)

open import Data.MIDI.AST using (MidiFile)
open import Data.MIDI.Codec using (bytesToHex)
open import Data.Musical.Pitch using (Pitch; pitch)
open import Data.Musical.Pitch.Solfege using (Do)
open import Data.Musical.Pitch.Accidental using (natural)
open import Data.Musical.Time using (SubBeatTime)
open import Data.Musical.Piece using (Piece)
open import Data.Musical.Music using (SoundInterval)
import Data.Musical.DSL.SubBeat as Sub
open import Data.Musical.Export.MusicXML using (renderSubSoundMusicXML)
open import Data.Musical.Export.MIDI using (subSoundPieceToMidi; renderSubSoundMIDI)

private
  instance
    2≢0 : NonZero 2
    2≢0 = _

  hq : Sub.HandlesQuarter (SubBeatTime 4 2)
  hq = Sub.subBeatQuarter 4 2

  he : Sub.HandlesEighth (SubBeatTime 4 2)
  he = Sub.subBeatEighth 4 2 {ok = tt}

  ♩  = Sub.♩  {hq = hq}
  ♩₂ = Sub.♩₂ {hq = hq}
  ♩· = Sub.♩· {he = he}
  ♪  = Sub.♪  {he = he}
  r₂ = Sub.rest₂ {hq = hq}
  r₁ = Sub.rest₁ {hq = hq}
  r♪ = Sub.rest♪ {he = he}

C4 : Pitch
C4 = pitch Do (+ 4) natural

peterPhrase : Sub.SubPhrase (SubBeatTime 4 2)
peterPhrase = let open Sub hiding (♩; ♩₂; ♩·; ♪) in phrases
  -- Bar 0 (pickup)
  ( r₂ ∷ r₁ ∷ r♪ ∷ ♪ (g 4)
  -- Bar 1 (C major)
  ∷ ♩ (c 5) ∷ ♪ (b 4) ∷ ♪ (c 5) ∷ ♪ (a 4) ∷ ♪ (g 4) ∷ ♪ (e 4) ∷ ♪ (g 4)
  -- Bar 2
  ∷ ♩ (c 5) ∷ ♪ (b 4) ∷ ♪ (c 5) ∷ ♪ (d 5) ∷ ♪ (c 5) ∷ ♪ (b 4) ∷ ♪ (a 4)
  -- Bar 3 (A♭ major)
  ∷ ♩ (c 5) ∷ ♪ (b♭ 4) ∷ ♪ (c 5) ∷ ♪ (a♭ 4) ∷ ♪ (g 4) ∷ ♪ (e♭ 4) ∷ ♪ (g 4)
  -- Bar 4 (half cadence + pickup to bar 5)
  ∷ ♩ (a♭ 4) ∷ ♪ (g 4) ∷ ♪ (a♭ 4) ∷ ♩· (e♭ 4) ∷ ♪ (b♭ 4)
  -- Bar 5 (E♭ major)
  ∷ ♩ (e♭ 5) ∷ ♪ (d 5) ∷ ♪ (e♭ 5) ∷ ♪ (c 5) ∷ ♪ (b♭ 4) ∷ ♪ (g 4) ∷ ♪ (b♭ 4)
  -- Bar 6
  ∷ ♩ (e♭ 5) ∷ ♪ (d 5) ∷ ♪ (e♭ 5) ∷ ♩· (c 5) ∷ ♪ (b 4)
  -- Bar 7 (B minor inflection)
  ∷ ♪ (d 5) ∷ ♪ (b 4) ∷ ♪ (f♯ 4) ∷ ♪ (b 4) ∷ ♩ (d 5) ∷ ♪ (c 5) ∷ ♪ (b 4)
  -- Bar 8 (cadence)
  ∷ ♩ (a 4) ∷ ♩₂ (g 4) ∷ r₁
  ∷ []
  )

peterSoundPiece : Piece (SubBeatTime 4 2) (SoundInterval C4)
peterSoundPiece = Sub.toSubBeatPiece 4 2 C4 peterPhrase

peterMusicXML : String
peterMusicXML = renderSubSoundMusicXML 9 4 2 peterSoundPiece

peterMidi : Maybe MidiFile
peterMidi = subSoundPieceToMidi 9 4 2 480 peterSoundPiece

peterMidiHex : Maybe String
peterMidiHex = Data.Maybe.map (λ bs → bytesToHex bs) (renderSubSoundMIDI 9 4 2 480 peterSoundPiece)
```
