# Example: Mary Had a Little Lamb

Encodes "Mary Had a Little Lamb" in C major (4/4 time, 8 measures)
using the declarative `Data.Musical.DSL.Beat` and exports it to MusicXML
and MIDI, as a melody and as a two-voice duet.

```agda
module Data.Musical.Examples.MaryHadALittleLamb where

open import Data.Integer using (+_)
open import Data.List using (List; []; _∷_)
import Data.Maybe
open import Data.Maybe using (Maybe)
open import Data.String using (String)

open import Data.MIDI.AST using (Byte; MidiFile)
open import Data.MIDI.Codec using (bytesToHex)
open import Data.Musical.Pitch using (Pitch; pitch)
open import Data.Musical.Pitch.Solfege using (Do; Mi)
open import Data.Musical.Time using (BeatTime)
open import Data.Musical.Piece using (Piece)
open import Data.Musical.Music using (MaybePitchInterval; SoundInterval)
open import Data.Musical.Polyphony using (PolyMusic; liftVoice; _∥_)
import Data.Musical.DSL.Beat as Beat
import Data.Musical.DSL.Relative as Rel
open import Data.Musical.Export.MusicXML using (renderSoundMusicXML; renderPolyMusicXML)
open import Data.Musical.Export.MIDI using (soundPieceToMidi; renderSoundMIDI; renderPolyMIDI)

C4 E4 : Pitch
C4 = pitch Do (+ 4) Beat.♮
E4 = pitch Mi (+ 4) Beat.♮

maryPhrase : Beat.Phrase
maryPhrase = let open Beat in phrases
  ( e 4 ∷ d 4 ∷ c 4 ∷ d 4
  ∷ e 4 ∷ e 4 ∷ ♩₂ (e 4)
  ∷ d 4 ∷ d 4 ∷ ♩₂ (d 4)
  ∷ e 4 ∷ g 4 ∷ ♩₂ (g 4)
  ∷ e 4 ∷ d 4 ∷ c 4 ∷ d 4
  ∷ e 4 ∷ e 4 ∷ e 4 ∷ e 4
  ∷ d 4 ∷ d 4 ∷ e 4 ∷ d 4
  ∷ ♩₂ (c 4) ∷ rest₂
  ∷ []
  )

maryHadALittleLamb : Piece (BeatTime 4) (MaybePitchInterval C4)
maryHadALittleLamb = Beat.toBeatPiece 4 C4 maryPhrase

maryRelative : Rel.RelPhrase
maryRelative = let open Rel in phrases
  ( ─    ∷ ↘ 2 ∷ ↘ 2 ∷ ↗ 2
  ∷ ↗ 2  ∷ ─   ∷ ♩₂ ─
  ∷ ↘ 2  ∷ ─   ∷ ♩₂ ─
  ∷ ↗ 2  ∷ ↗ 3 ∷ ♩₂ ─
  ∷ ↘ 3  ∷ ↘ 2 ∷ ↘ 2 ∷ ↗ 2
  ∷ ↗ 2  ∷ ─   ∷ ─   ∷ ─
  ∷ ↘ 2  ∷ ─   ∷ ↗ 2 ∷ ↘ 2
  ∷ ♩₂ (↘ 2) ∷ rest₂
  ∷ []
  )

maryFromRelative : Piece (BeatTime 4) (MaybePitchInterval E4)
maryFromRelative = Rel.toBeatPiece 4 E4 maryRelative

marySoundPiece : Piece (BeatTime 4) (SoundInterval C4)
marySoundPiece = Beat.toBeatSoundPiece 4 C4 maryPhrase

maryMusicXML : String
maryMusicXML = renderSoundMusicXML 8 4 marySoundPiece

maryMidi : Maybe MidiFile
maryMidi = soundPieceToMidi 8 4 480 marySoundPiece

maryMidiHex : Maybe String
maryMidiHex = Data.Maybe.map (λ bs → bytesToHex bs) (renderSoundMIDI 8 4 480 marySoundPiece)

maryBassPhrase : Beat.Phrase
maryBassPhrase = let open Beat in phrases
  ( ♩₄ (c 3) ∷ ♩₄ (c 3) ∷ ♩₄ (g 3) ∷ ♩₄ (c 3)
  ∷ ♩₄ (c 3) ∷ ♩₄ (c 3) ∷ ♩₂ (g 3) ∷ ♩₂ (g 3)
  ∷ ♩₂ (c 3) ∷ rest₂
  ∷ []
  )

maryDuet : Piece (BeatTime 4) PolyMusic
maryDuet = liftVoice marySoundPiece ∥ liftVoice (Beat.toBeatSoundPiece 4 C4 maryBassPhrase)

maryDuetMidiHex : Maybe String
maryDuetMidiHex = Data.Maybe.map (λ bs → bytesToHex bs) (renderPolyMIDI 8 4 480 maryDuet)

maryDuetMusicXML : String
maryDuetMusicXML = renderPolyMusicXML 8 4 maryDuet
```
