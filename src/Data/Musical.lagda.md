# Musical

Index module: importing it type-checks the whole library (including the
tests and the worked example).

```agda
module Data.Musical where

import Data.MIDI.AST
import Data.MIDI.Codec
import Data.Musical.Pitch
import Data.Musical.Pitch.Accidental
import Data.Musical.Pitch.Interval
import Data.Musical.Pitch.Octave
import Data.Musical.Pitch.Solfege
import Data.Musical.Time
import Data.Musical.Piece
import Data.Musical.Pointwise
import Data.Musical.Music
import Data.Musical.Polyphony
import Data.Musical.Events
import Data.Musical.Sound
import Data.Musical.Pitch.Equality
import Data.Musical.Evolution
import Data.Musical.Evolution.Change
import Data.Musical.Transpose
import Data.Musical.Sequence
import Data.Musical.TimeMaps
import Data.Musical.TimeAdjunction
import Data.Musical.Articulation
import Data.Musical.Articulation.Map
import Data.Musical.Articulation.Stretch
import Data.Musical.Articulation.Evolution
import Data.Musical.Articulation.Sounds
import Data.Musical.Sample
import Data.Musical.DSL.Beat
import Data.Musical.DSL.SubBeat
import Data.Musical.DSL.Relative
import Data.Musical.Export.MIDI
import Data.Musical.Export.MusicXML
import Data.Musical.Examples.MaryHadALittleLamb
import Data.Musical.Examples.PeterAndTheWolf
import Data.Musical.Tests
```
