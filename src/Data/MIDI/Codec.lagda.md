# MIDI Encoder and Decoder

Binary encoder for Standard MIDI Files (`MidiFile`) into `List Byte`,
plus decoders for the fixed-width integers and variable-length
quantities (VLQs) that it uses.

Status: only the encoder is complete. There is no `decodeMidi` for whole
files and no round-trip theorem yet. As a partial check, the encoder is
tested against the examples in the Standard MIDI File specification (see
`Data.Musical.Tests`), including `decodeVLQ (encodeVLQ n)` on those
values. Proving `decodeVLQ (encodeVLQ n) ≡ just (n , [])` in general, and
then `decodeMidi (encodeMidi m) ≡ just m`, remain future work.

Fixed-width encoders truncate their argument modulo the width (`mod256`);
callers (see `Data.Musical.Export.MIDI`) are responsible for supplying
values that fit.

```agda
module Data.MIDI.Codec where

open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.Char using (Char)
open import Data.String using (String; fromList)
open import Data.Nat using (ℕ; NonZero; zero; suc; _+_; _*_; _∸_; _<_; _<?_; _≤?_; _≡ᵇ_)
open import Data.Nat.DivMod using (_/_; _%_; m%n<n)
open import Data.Nat.Properties using (≤-trans; ≤-refl; <⇒≤; m≤n⇒m≤n+o; +-mono-≤)
open import Data.Fin using (Fin; toℕ; fromℕ<)
open import Data.Fin.Properties using (toℕ<n)
open import Data.List using (List; []; _∷_; _++_; length; concatMap; splitAt)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Maybe using (Maybe; just; nothing; _>>=_)
open import Data.Unit using (tt)
open import Relation.Nullary using (yes; no)
open import Relation.Nullary.Decidable using (True; fromWitness; toWitness; does)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Data.MIDI.AST

------------------------------------------------------------------------
-- Bounded Byte helpers
------------------------------------------------------------------------

private
  instance
    256≢0 : NonZero 256
    256≢0 = _

    128≢0 : NonZero 128
    128≢0 = _

  mod256 : ℕ → Byte
  mod256 n = byte (n % 256) {{fromWitness (m%n<n n 256)}}

  add128 : (n : ℕ) → n < 128 → n + 128 < 256
  add128 n n<128 = +-mono-≤ n<128 ≤-refl

------------------------------------------------------------------------
-- Big-endian fixed-width integers
------------------------------------------------------------------------

encodeWord16BE : ℕ → List Byte
encodeWord16BE n = mod256 (n / 256) ∷ mod256 n ∷ []

encodeWord32BE : ℕ → List Byte
encodeWord32BE n =
  let n₁ = n / 256
      n₂ = n₁ / 256
      n₃ = n₂ / 256
  in mod256 n₃ ∷ mod256 n₂ ∷ mod256 n₁ ∷ mod256 n ∷ []

decodeWord16BE : List Byte → Maybe (ℕ × List Byte)
decodeWord16BE (b₁ ∷ b₀ ∷ rest) = just (val b₁ * 256 + val b₀ , rest)
decodeWord16BE _                = nothing

decodeWord32BE : List Byte → Maybe (ℕ × List Byte)
decodeWord32BE (b₃ ∷ b₂ ∷ b₁ ∷ b₀ ∷ rest) =
  just ((((val b₃ * 256 + val b₂) * 256 + val b₁) * 256 + val b₀) , rest)
decodeWord32BE _ = nothing

------------------------------------------------------------------------
-- Variable-Length Quantities (VLQ)
------------------------------------------------------------------------

private
  encodeVLQ-go : ℕ → ℕ → List Byte → List Byte
  encodeVLQ-go zero    _ acc = acc
  encodeVLQ-go (suc f) n acc with n / 128
  ... | zero = byte (n % 128 + 128) {{fromWitness (add128 (n % 128) (m%n<n n 128))}} ∷ acc
  ... | q@(suc _) =
    let lo = byte (n % 128 + 128) {{fromWitness (add128 (n % 128) (m%n<n n 128))}}
    in encodeVLQ-go f q (lo ∷ acc)

encodeVLQ : ℕ → List Byte
encodeVLQ n with n / 128
... | zero      = byte (n % 128) {{fromWitness (≤-trans (m%n<n n 128) (m≤n⇒m≤n+o 128 ≤-refl))}} ∷ []
... | q@(suc _) = encodeVLQ-go (suc n) q (byte (n % 128) {{fromWitness (≤-trans (m%n<n n 128) (m≤n⇒m≤n+o 128 ≤-refl))}} ∷ [])

decodeVLQ-go : ℕ → List Byte → Maybe (ℕ × List Byte)
decodeVLQ-go acc []       = nothing
decodeVLQ-go acc (b ∷ bs) with val b <? 128
... | yes _ = just (acc * 128 + val b , bs)
... | no  _ = decodeVLQ-go (acc * 128 + (val b ∸ 128)) bs

decodeVLQ : List Byte → Maybe (ℕ × List Byte)
decodeVLQ = decodeVLQ-go 0

------------------------------------------------------------------------
-- Events, Tracks, and MidiFile encoding
------------------------------------------------------------------------

encodeEvent : MidiEvent → List Byte
encodeEvent (noteOff ch k v) =
  mod256 (128 + toℕ ch) ∷
  mod256 (toℕ k)        ∷
  mod256 (toℕ v)        ∷ []
encodeEvent (noteOn ch k v) =
  mod256 (144 + toℕ ch) ∷
  mod256 (toℕ k)        ∷
  mod256 (toℕ v)        ∷ []
encodeEvent (metaTempo t) =
  let t₁ = t / 256
      t₂ = t₁ / 256
  in byte 255 ∷ byte 81 ∷ byte 3 ∷
     mod256 t₂ ∷ mod256 t₁ ∷ mod256 t ∷ []
encodeEvent metaEndOfTrack =
  byte 255 ∷ byte 47 ∷ byte 0 ∷ []

encodeTrackEvent : TrackEvent → List Byte
encodeTrackEvent (d at ev) = encodeVLQ d ++ encodeEvent ev

encodeTrack : Track → List Byte
encodeTrack trk =
  let body = concatMap encodeTrackEvent trk
  in (byte 77 ∷ byte 84 ∷ byte 114 ∷ byte 107 ∷ []) ++
     encodeWord32BE (length body) ++
     body

encodeMidi : MidiFile → List Byte
encodeMidi (midiFile fmt div trks) =
  (byte 77 ∷ byte 84 ∷ byte 104 ∷ byte 100 ∷ []) ++
  encodeWord32BE 6 ++
  encodeWord16BE (toℕ fmt) ++
  encodeWord16BE (length trks) ++
  encodeWord16BE div ++
  concatMap encodeTrack trks

private
  hexDigit : ℕ → Char
  hexDigit 0  = '0'
  hexDigit 1  = '1'
  hexDigit 2  = '2'
  hexDigit 3  = '3'
  hexDigit 4  = '4'
  hexDigit 5  = '5'
  hexDigit 6  = '6'
  hexDigit 7  = '7'
  hexDigit 8  = '8'
  hexDigit 9  = '9'
  hexDigit 10 = 'a'
  hexDigit 11 = 'b'
  hexDigit 12 = 'c'
  hexDigit 13 = 'd'
  hexDigit 14 = 'e'
  hexDigit _  = 'f'

  instance
    16≢0 : NonZero 16
    16≢0 = _

bytesToHex : List Byte → String
bytesToHex = fromList ∘ concatMap (λ b → hexDigit (val b / 16) ∷ hexDigit (val b % 16) ∷ [])
  where open import Function using (_∘_)
```
