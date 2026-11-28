# musical

A music library in Agda whose guiding idea is that **music is a functor**.

A `Piece` is a functor `Time ⟶ Music`:

- `Time` is a category (today: a thin category from a poset such as
  `ℕ × Fin n`, i.e. bars and beats; see `Data.Musical.Time`);
- `Music` is a category whose objects are musical states (a pitch, a
  rest, a chord) and whose morphisms are the ways one state can lead to
  another (pitch intervals; see `Data.Musical.Pitch.Interval` and
  `Data.Musical.Music`);
- structure on pieces comes from structure on those categories:
  transposition is post-composition with a functor
  (`mapMusic`), re-timing is pre-composition (`reindexTime`), and
  polyphony is the monoidal structure of `Music` applied pointwise
  (`Data.Musical.Polyphony`).

## Direction

The project is meant to be a **categorical model of music**, not just a
score toolchain. Importing and exporting scores (MusicXML, MIDI) exists
to make the model tangible, but the library is judged by how much musical
structure is captured by categorical structure, and by what can be
*proved* about it.

### Where it stands (honest assessment)

The scaffolding exists, but the categories are still thinner than the
ambition:

- Morphisms between pitches are determined by their endpoints
  (`Diff m n` has a single inhabitant), so every function from time to
  `Sound` is automatically a functor. `Piece` is, for now, a function
  from time points to sounds with extra bureaucracy.
- `PolyMusic` is `List Sound` with all hom-sets trivial, so its monoidal
  axioms hold by `tt`.
- The `SoundInterval` category cannot distinguish `attack p` from
  `sustain p`; articulation lives outside the categorical layer.

### Roadmap

Work that would make the categorical structure carry weight:

1. **Transposition.** *(Done: `Data.Musical.Transpose`.)* `transposeP n`
   re-spells by semitone number, so it is an action of `ℤ` on the nose
   (`transposeP-+`) but the unit law holds only in the tempered setoid
   (`transposeP 0` turns D♭ into C♯). For any `E ⊑ tempered` it is an
   endofunctor `transposeEvo` of `Evolution E` (legal histories stay
   legal), it commutes with time reindexing as a natural isomorphism
   (`transpose-reindex`, from the general `postcompose-precompose`), and
   it distributes over voice concatenation. Remaining: the action law as
   a natural isomorphism of functors, and compatibility with export.
2. **Non-trivial morphisms in `Music`.** *(Started; prototype alternative in `Data.Musical.Articulation`.)* `Data.Musical.Evolution`
   defines `Evolution`, the free category on the quiver of legal
   articulation steps (`toRest`, `toAttack`, `holdAttack`, `holdSustain`;
   a hold must keep the same pitch, as judged by a chosen `PitchEq`). A morphism is a path, so a
   `Piece … Evolution` records how the state evolves, and functoriality
   is a real constraint: `F₁ (g ∘ h)` is the concatenated path.
   `beatPiece?` builds such a piece from a `Sound` stream when it is
   legal (an orphan or mismatched `sustain` is rejected). `Evolution E`
   is parametrised by the equality on pitch: `spelling` (C♯ ≠ D♭) or
   `tempered` (C♯ = D♭), related by `spelling ⊑ tempered`, which induces a
   functor `Evolution spelling → Evolution tempered`
   (`Data.Musical.Evolution.Change`). MIDI export is typed on `tempered`,
   MusicXML on `spelling`. Morphism equality is "same length, step by
   step"; paths of different length are never identified. Remaining: the DSL hook `toBeatEvolution?` (Beat DSL phrases are legal by construction; other DSLs still to do), and
   re-articulation (attack of the same pitch) as a distinct step.
3. **Sequential composition.** *(Done: `Data.Musical.Sequence`.)* `cat L p q`
   plays `p` for `L` steps and then `q`; unlike parallel composition it
   needs a legal join, so the obligation is part of its type.
4. **Time as a real structure.** *(Started: `Data.Musical.TimeMaps`.)*
   Meters (`beatToLine`, `subBeatToLine`), scaling and delay are functors
   between time categories; pieces over the line of steps are heard in
   any meter by `precompose`, and sub-beat grids now support `Evolution`
   pieces. Remaining: meter changes mid-piece, non-integral scaling,
   relating bar grids to each other.
5. **A proper monoidal structure for voices** with voice identity (so
   `∥` is not position-sensitive) and non-trivial homs, with symmetry
   where appropriate.
6. **Correctness theorems for export.** Finish the MIDI codec round trip
   (`decodeMidi (encodeMidi m) ≡ just m`), then show that export
   respects the categorical operations above.
7. **Harmony and tonality** (`Diatonic`, scales, keys) as additional
   categories or functors out of pitch.

## Layout

| Module | Purpose |
| --- | --- |
| `Data.Musical.Pitch.*` | Pitches (solfège, accidentals, octaves) and the interval categories `ℤ-Cat`, `PitchInterval` |
| `Data.Musical.Time` | Time categories (`BeatTime`, `SubBeatTime`) |
| `Data.Musical.Piece` | `Pieces T M = [ T , M ]` (functor category), `Piece` objects, `postcompose`/`precompose` as functors between functor categories |
| `Data.Musical.Pointwise` | Pointwise monoidal structure on `Pieces T M` from any `Monoidal M`: tensor bifunctor, unit, unitors, associator, coherence |
| `Data.Musical.Music` | `Sound` (rest / attack / sustain) and the thin category `SoundInterval` |
| `Data.Musical.Polyphony` | `PolyMusic`; `_∥_` is the pointwise tensor, and `polyPieces` is the monoidal category of polyphonic pieces |
| `Data.Musical.DSL.*` | Melody DSLs (beat, sub-beat, relative semitones) |
| `Data.Musical.Pitch.Equality` | `PitchEq`: the `spelling` and `tempered` setoids on `Pitch` and the refinement `spelling ⊑ tempered` |
| `Data.Musical.Articulation` | Prototype: `Art S`, the category of states (rest / sounding a pitch of the setoid `S`) with articulation in the morphisms; identity is a hold |
| `Data.Musical.Articulation.Map` | A map of setoids induces a functor `Art S → Art T` (e.g. along `spelling ⊑ tempered`) |
| `Data.Musical.Articulation.Stretch` | Stretching by `⌊i/2⌋` keeps one onset and holds, instead of repeating attacks |
| `Data.Musical.Articulation.Evolution` | `articulate : Evolution E ⇒ Art`, so every stream piece becomes an `Art` piece |
| `Data.Musical.Articulation.Sounds` | `lineSounds`: reads an `Art` piece back as a `Sound` stream (attacks from `hbegin`/`strike`, sustains from `hold`); `artPieceToMidi` / `artPieceToMusicXML` export through it |
| `Data.Musical.TimeMaps` | Time functors: meters into the line of steps, scaling, delay |
| `Data.Musical.TimeAdjunction` | `scale k ⊣ decimate k` and `advance d ⊣ shift d` as `Adjoint`s of `LineTime` endofunctors |
| `Data.Musical.Sequence` | Sequential composition `cat` of legal streams: the join is an explicit obligation (`Join`, free for rests and attacks); unit, prefix/suffix and associativity laws; `catPiece` |
| `Data.Musical.Transpose` | Transposition: canonical spelling, `ℤ`-action, endofunctor of `Evolution`, naturality in time |
| `Data.Musical.Sound` | `Snd A` and `Sound`; lifting a setoid on `A` to `Snd A` |
| `Data.Musical.Evolution` | `Evolution` path category of articulation steps; legal streams as functors `BeatTime n → Evolution` |
| `Data.Musical.Events` | Interpretation of `Sound` streams as timed events; bar splitting and ties |
| `Data.Musical.Sample` | Finite grids and sampling of pieces for export |
| `Data.Musical.Export.{MIDI,MusicXML}` | Exporters |
| `Data.MIDI.{AST,Codec}` | Typed MIDI AST and binary encoder |
| `Data.Musical.Examples.*` | Worked examples (Mary Had a Little Lamb) |
| `Data.Musical.Tests` | Unit tests, checked by the type checker |

Everything is checked with `--safe --without-K` (set in `musical.agda-lib`).

## Exporter semantics

Both exporters share one interpretation of a `Sound` stream
(`Data.Musical.Events`): `attack` starts a note, `sustain` extends the
previous note of the same sounding pitch, and a `sustain` that continues
nothing starts a new note. MusicXML output cuts notes at barlines and
ties them, and splits odd durations into notatable values. MIDI export
returns `nothing` (rather than a silently altered file) for pitches
outside 0–127, an invalid division, or a sub-beat count that does not
divide `ppqn`.

Limitations: sub-beat `Evolution` pieces exist but are not yet wired into the exporters; `∥` identifies voices by position (see
`Data.Musical.Polyphony`); the MIDI codec is encode-only; MusicXML note
types are approximate for subdivisions that do not map onto standard note
values.

## Building

Tested with Agda 2.7.0.1, agda-stdlib v2.3 and agda-categories v0.3.0.
The XML printer comes from the `parsnip` submodule, whose remote is an
SSH URL (`git@github.com:cspollard/parsnip.git`), so cloning needs access
to it:

```sh
git submodule update --init
make check      # type-check everything, including the unit tests
make examples   # regenerate mary*.musicxml and mary*.mid (needs GHC and xxd)
```
