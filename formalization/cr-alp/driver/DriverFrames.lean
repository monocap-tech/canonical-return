import Short

/-! The two fixed sectors of the frozen CR-ALP input. The indices are the same as the data
exporter: 43/42 low modes and 382/383 bank modes. This does not assert any numerical inequality. -/

namespace CRALP.Driver

open CRALP.Short

def evenFrame : Frame where
  s := 1
  even := true
  n := 43
  idx := fun i => 2 * i.val + 1
  N := 382
  bank := fun b => 2 * (b.val + 43) + 1
  hs := by norm_num
  idx_par := by
    intro i
    simp [pow_add, pow_mul]
  bank_par := by
    intro b
    simp [pow_add, pow_mul]
  idx_pos := by intro i; omega
  bank_pos := by intro b; omega
  idx_inj := by
    intro i k h
    change 2 * i.val + 1 = 2 * k.val + 1 at h
    apply Fin.ext
    omega
  bank_new := by
    intro b i h
    have hi := i.isLt
    omega

def oddFrame : Frame where
  s := -1
  even := false
  n := 42
  idx := fun i => 2 * i.val + 2
  N := 383
  bank := fun b => 2 * (b.val + 42) + 2
  hs := by norm_num
  idx_par := by
    intro i
    simp [pow_add, pow_mul]
  bank_par := by
    intro b
    simp [pow_add, pow_mul]
  idx_pos := by intro i; omega
  bank_pos := by intro b; omega
  idx_inj := by
    intro i k h
    change 2 * i.val + 2 = 2 * k.val + 2 at h
    apply Fin.ext
    omega
  bank_new := by
    intro b i h
    have hi := i.isLt
    omega

end CRALP.Driver

#print axioms CRALP.Driver.evenFrame
#print axioms CRALP.Driver.oddFrame
