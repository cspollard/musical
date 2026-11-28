# Note Events

`Sound`s are sampled once per time step: `attack p` starts a note,
`sustain p` continues it and `rest` is silence. This module turns such a
stream into *events with durations* (`Event`), and cuts an event stream
into bars (`Cell`s carrying tie information). Both exporters (MIDI and
MusicXML) build on this single interpretation, so they agree on what a
stream of `Sound`s means.

Interpretation of a stream:

- `attack p` always starts a new note.
- `sustain q` extends the preceding note only if that note has the same
  sounding pitch (compared by semitone number, so enharmonic spellings
  count as the same pitch). A `sustain` that continues nothing (after a
  rest, at the start of the stream, or with a different pitch) starts a
  new note rather than being dropped.
- Runs of `rest` are merged into a single rest.

```agda
module Data.Musical.Events where

open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.Nat using (ℕ; zero; suc; _+_; _∸_; _<ᵇ_; _≡ᵇ_)
open import Data.Integer using (_≟_)
open import Data.List using (List; []; _∷_; _++_; map; foldr; reverse)
open import Data.Product using (_×_; _,_)
open import Relation.Nullary.Decidable using (does)

open import Data.Musical.Pitch using (Pitch)
open import Data.Musical.Pitch.Interval using (semitones)
open import Data.Musical.Music using (Sound; rest; attack; sustain)

data Event : Set where
  sounding : Pitch → ℕ → Event
  resting  : ℕ → Event

duration : Event → ℕ
duration (sounding _ d) = d
duration (resting d)    = d

resize : Event → ℕ → Event
resize (sounding p _) d = sounding p d
resize (resting _)    d = resting d

private
  data Cursor : Set where
    idle  : Cursor
    quiet : ℕ → Cursor
    held  : Pitch → ℕ → Cursor

  flush : Cursor → List Event
  flush idle       = []
  flush (quiet k)  = resting k ∷ []
  flush (held p k) = sounding p k ∷ []

  go : Cursor → List Sound → List Event
  go c []              = flush c
  go c (rest ∷ xs)     with c
  ... | quiet k = go (quiet (suc k)) xs
  ... | _       = flush c ++ go (quiet 1) xs
  go c (attack p ∷ xs) = flush c ++ go (held p 1) xs
  go c (sustain q ∷ xs) with c
  ... | held p k =
        if does (semitones p ≟ semitones q)
        then go (held p (suc k)) xs
        else sounding p k ∷ go (held q 1) xs
  ... | _ = flush c ++ go (held q 1) xs

toEvents : List Sound → List Event
toEvents = go idle
```

## Cutting into bars

A `Cell` is (a piece of) an event. When an event crosses a barline it is
split in two, with `tieOut` set on the first piece and `tieIn` on the
second.

```agda
record Cell : Set where
  constructor cell
  field
    event  : Event
    tieIn  : Bool
    tieOut : Bool

open Cell public

private
  fuelFor : List Event → ℕ
  fuelFor = foldr (λ e n → duration e + suc n) 1

  closeBar : List Cell → List (List Cell) → List (List Cell)
  closeBar []  bars = bars
  closeBar cur bars = reverse cur ∷ bars

  -- fuel, bar length, room left in the bar, current bar (reversed),
  -- finished bars (reversed), pending events (with incoming tie flag).
  -- Fuel is the total pending duration plus length, which suffices
  -- whenever the bar length is positive.
  cut : ℕ → ℕ → ℕ → List Cell → List (List Cell) → List (Event × Bool) →
        List (List Cell)
  cut _       _ _    cur bars []             = reverse (closeBar cur bars)
  cut zero    _ _    cur bars _              = reverse (closeBar cur bars)
  cut (suc f) L room cur bars ((e , ti) ∷ ws)
    with duration e <ᵇ room | duration e ≡ᵇ room
  ... | true  | _     = cut f L (room ∸ duration e) (cell e ti false ∷ cur) bars ws
  ... | false | true  = cut f L L [] (reverse (cell e ti false ∷ cur) ∷ bars) ws
  ... | false | false =
        cut f L L []
            (reverse (cell (resize e room) ti true ∷ cur) ∷ bars)
            ((resize e (duration e ∸ room) , true) ∷ ws)

splitBars : ℕ → List Event → List (List Cell)
splitBars L es = cut (fuelFor es) L L [] [] (map (λ e → e , false) es)
```
