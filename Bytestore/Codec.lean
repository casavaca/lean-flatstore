/-!
# Fixed-width codecs

A field value is stored as one 64-bit word. `WordCodec α` says how, and proves that decoding an
encoded value gives it back. Encoding need not be onto: `dec` may map unused words anywhere.
-/

namespace Bytestore

class WordCodec (α : Type) where
  enc : α → UInt64
  dec : UInt64 → α
  dec_enc : ∀ a, dec (enc a) = a

attribute [simp] WordCodec.dec_enc

instance : WordCodec UInt64 where
  enc a := a
  dec w := w
  dec_enc _ := rfl

instance : WordCodec UInt32 where
  enc a := a.toUInt64
  dec w := w.toUInt32
  dec_enc a := by simp

instance : WordCodec UInt16 where
  enc a := a.toUInt64
  dec w := w.toUInt16
  dec_enc a := by simp

instance : WordCodec UInt8 where
  enc a := a.toUInt64
  dec w := w.toUInt8
  dec_enc a := by simp

instance : WordCodec Bool where
  enc b := if b then 1 else 0
  dec w := w != 0
  dec_enc b := by cases b <;> decide

end Bytestore
