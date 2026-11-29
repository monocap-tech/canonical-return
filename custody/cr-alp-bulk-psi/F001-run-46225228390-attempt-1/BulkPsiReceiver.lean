import BulkLogReceiver

/-! Generic receiver for the finite Euler-Maclaurin expression inside the original 046
`psi_pair(1/4, nu_j/2)`: shift 512, 90 correction terms.
Outward rounding is computed here and proved sound once, so no per-operation witness is needed.
The remainder bound is not part of this file: the boxes enclose the finite expression only. -/
namespace CRALP.BulkPsi
open Finset
open scoped BigOperators
open CRALP.GridTrace CRALP.DirectedEvaluation CRALP.DirectedInterval
set_option maxRecDepth 200000

def fl (n d : ℤ) : ℤ := n / d
def ce (n d : ℤ) : ℤ := -((-n) / d)

theorem flLe (n : ℤ) {d : ℤ} (hd : 0 < d) : fl n d * d ≤ n :=
  Int.ediv_mul_le n hd.ne'

theorem leCe (n : ℤ) {d : ℤ} (hd : 0 < d) : n ≤ ce n d * d := by
  have h : (-n) / d * d ≤ -n := Int.ediv_mul_le (-n) hd.ne'
  unfold ce
  rw [neg_mul]
  linarith

def lo4 (a b c d : ℤ) : ℤ := min (min a b) (min c d)
def hi4 (a b c d : ℤ) : ℤ := max (max a b) (max c d)

theorem lo4a (a b c d : ℤ) : lo4 a b c d ≤ a := le_trans (min_le_left _ _) (min_le_left _ _)
theorem lo4b (a b c d : ℤ) : lo4 a b c d ≤ b := le_trans (min_le_left _ _) (min_le_right _ _)
theorem lo4c (a b c d : ℤ) : lo4 a b c d ≤ c := le_trans (min_le_right _ _) (min_le_left _ _)
theorem lo4d (a b c d : ℤ) : lo4 a b c d ≤ d := le_trans (min_le_right _ _) (min_le_right _ _)
theorem hi4a (a b c d : ℤ) : a ≤ hi4 a b c d := le_trans (le_max_left _ _) (le_max_left _ _)
theorem hi4b (a b c d : ℤ) : b ≤ hi4 a b c d := le_trans (le_max_right _ _) (le_max_left _ _)
theorem hi4c (a b c d : ℤ) : c ≤ hi4 a b c d := le_trans (le_max_left _ _) (le_max_right _ _)
theorem hi4d (a b c d : ℤ) : d ≤ hi4 a b c d := le_trans (le_max_right _ _) (le_max_right _ _)

def gmul (a b : Grid) : Grid :=
  ⟨fl (lo4 (a.lo*b.lo) (a.lo*b.hi) (a.hi*b.lo) (a.hi*b.hi)) logScale,
   ce (hi4 (a.lo*b.lo) (a.lo*b.hi) (a.hi*b.lo) (a.hi*b.hi)) logScale⟩

theorem gmulOK (a b : Grid) : mulOK a b (gmul a b) := by
  have l := flLe (lo4 (a.lo*b.lo) (a.lo*b.hi) (a.hi*b.lo) (a.hi*b.hi)) scalePos
  have u := leCe (hi4 (a.lo*b.lo) (a.lo*b.hi) (a.hi*b.lo) (a.hi*b.hi)) scalePos
  unfold mulOK mulCornerOK
  exact ⟨⟨l.trans (lo4a _ _ _ _), (hi4a _ _ _ _).trans u⟩,
    ⟨l.trans (lo4b _ _ _ _), (hi4b _ _ _ _).trans u⟩,
    ⟨l.trans (lo4c _ _ _ _), (hi4c _ _ _ _).trans u⟩,
    ⟨l.trans (lo4d _ _ _ _), (hi4d _ _ _ _).trans u⟩⟩

theorem gmulSound {a b : Grid} {x y : ℝ} (ha : Encl a x) (hb : Encl b y) :
    Encl (gmul a b) (x*y) := mulSound ha hb (gmulOK a b)

def gdiv (a b : Grid) : Grid :=
  ⟨lo4 (fl (a.lo*logScale) b.lo) (fl (a.lo*logScale) b.hi)
      (fl (a.hi*logScale) b.lo) (fl (a.hi*logScale) b.hi),
   hi4 (ce (a.lo*logScale) b.lo) (ce (a.lo*logScale) b.hi)
      (ce (a.hi*logScale) b.lo) (ce (a.hi*logScale) b.hi)⟩

theorem cornerOK (lo hi a b : ℤ) (hb : 0 < b) (hl : lo ≤ fl (a*logScale) b)
    (hu : ce (a*logScale) b ≤ hi) : divCornerOK a b ⟨lo,hi⟩ :=
  ⟨hb, (mul_le_mul_of_nonneg_right hl hb.le).trans (flLe _ hb),
    (leCe _ hb).trans (mul_le_mul_of_nonneg_right hu hb.le)⟩

theorem gdivOK (a b : Grid) (h : 0 < b.lo ∧ 0 < b.hi) : divOK a b (gdiv a b) := by
  unfold divOK gdiv
  exact ⟨cornerOK _ _ _ _ h.1 (lo4a _ _ _ _) (hi4a _ _ _ _),
    cornerOK _ _ _ _ h.2 (lo4b _ _ _ _) (hi4b _ _ _ _),
    cornerOK _ _ _ _ h.1 (lo4c _ _ _ _) (hi4c _ _ _ _),
    cornerOK _ _ _ _ h.2 (lo4d _ _ _ _) (hi4d _ _ _ _)⟩

theorem gdivSound {a b : Grid} {x y : ℝ} (ha : Encl a x) (hb : Encl b y)
    (h : 0 < b.lo ∧ 0 < b.hi) : Encl (gdiv a b) (x/y) := divSound ha hb (gdivOK a b h)

def gsum (f : ℕ → Grid) : ℕ → Grid
  | 0 => point 0
  | n+1 => plus (gsum f n) (f n)

theorem gsumSound (f : ℕ → Grid) (x : ℕ → ℝ) (n : ℕ) :
    (∀ i < n, Encl (f i) (x i)) → Encl (gsum f n) (∑ i ∈ range n, x i) := by
  induction n with
  | zero =>
    intro _
    rw [Finset.sum_range_zero]
    show Encl (point 0) 0
    simpa only [Int.cast_zero] using pointSound 0
  | succ n ih =>
    intro h
    rw [Finset.sum_range_succ]
    exact plusSound (ih (fun i hi => h i (by omega))) (h n (by omega))

/-- nu_j/2 as the original program rounds it. -/
def halfG (j : ℤ) : Grid := gdiv (gmul (point j) CRALP.BulkTrig.nu0) (point 2)

theorem twoPos : 0 < (point 2).lo ∧ 0 < (point 2).hi := by decide
theorem fourPos : 0 < (point 4).lo ∧ 0 < (point 4).hi := by decide

theorem halfSound (j : ℤ) : Encl (halfG j) (((j:ℝ)*(Real.pi/(11/5)))/2) := by
  have h := gdivSound (gmulSound (pointSound j) CRALP.BulkTrig.nu0Sound) (pointSound 2) twoPos
  unfold halfG
  simpa only [Int.cast_ofNat] using h

/-- 1/4 + m, and the reciprocal of 1/4 + m + iY, as grid boxes. -/
def sx (m : ℕ) : Grid := gdiv (point (4*(m:ℤ)+1)) (point 4)
def den (y : Grid) (m : ℕ) : Grid := plus (gmul (sx m) (sx m)) (gmul y y)
def h0 (y : Grid) (m : ℕ) : Grid := gdiv (sx m) (den y m)
def h1 (y : Grid) (m : ℕ) : Grid := gdiv (negative y) (den y m)
def ht (y : Grid) (m : ℕ) : Grid :=
  minus (gmul (h0 y m) (h0 y m)) (gmul (h1 y m) (h1 y m))

noncomputable def eX (m : ℕ) : ℝ := 1/4+(m:ℝ)
noncomputable def w0 (Y : ℝ) (m : ℕ) : ℝ := eX m/(eX m*eX m+Y*Y)
noncomputable def w1 (Y : ℝ) (m : ℕ) : ℝ := (-Y)/(eX m*eX m+Y*Y)
noncomputable def wt (Y : ℝ) (m : ℕ) : ℝ := w0 Y m*w0 Y m-w1 Y m*w1 Y m

theorem sxSound (m : ℕ) : Encl (sx m) (eX m) := by
  have h := gdivSound (pointSound (4*(m:ℤ)+1)) (pointSound 4) fourPos
  have e : ((4*(m:ℤ)+1 : ℤ):ℝ)/((4:ℤ):ℝ) = eX m := by
    unfold eX
    push_cast
    ring
  rw [e] at h
  exact h

theorem recipSound {y : Grid} {Y : ℝ} (hy : Encl y Y) (m : ℕ)
    (hp : 0 < (den y m).lo ∧ 0 < (den y m).hi) :
    Encl (h0 y m) (w0 Y m) ∧ Encl (h1 y m) (w1 Y m) ∧ Encl (ht y m) (wt Y m) := by
  have hd : Encl (den y m) (eX m*eX m+Y*Y) :=
    plusSound (gmulSound (sxSound m) (sxSound m)) (gmulSound hy hy)
  have a : Encl (h0 y m) (w0 Y m) := gdivSound (sxSound m) hd hp
  have b : Encl (h1 y m) (w1 Y m) := gdivSound (negativeSound hy) hd hp
  exact ⟨a, b, minusSound (gmulSound a a) (gmulSound b b)⟩

/-- Powers u^(n+1) of u = z^2, z the reciprocal at shift 512, in components. -/
noncomputable def pR (Y : ℝ) : ℕ → ℝ × ℝ
  | 0 => (wt Y 512, w0 Y 512*w1 Y 512+w1 Y 512*w0 Y 512)
  | n+1 => ((pR Y n).1*wt Y 512-(pR Y n).2*(w0 Y 512*w1 Y 512+w1 Y 512*w0 Y 512),
      (pR Y n).1*(w0 Y 512*w1 Y 512+w1 Y 512*w0 Y 512)+(pR Y n).2*wt Y 512)

/-- B_{2(i+1)}/(2(i+1)) and B_{2(i+1)} from supplied numerators and denominators. -/
def bgG (num dn : ℕ → ℤ) (i : ℕ) : Grid := gdiv (point (num i)) (point (dn i*(2*((i:ℤ)+1))))
def bG (num dn : ℕ → ℤ) (i : ℕ) : Grid := gdiv (point (num i)) (point (dn i))
noncomputable def bgR (num dn : ℕ → ℤ) (i : ℕ) : ℝ :=
  ((num i : ℤ):ℝ)/((dn i*(2*((i:ℤ)+1)) : ℤ):ℝ)
noncomputable def bR (num dn : ℕ → ℤ) (i : ℕ) : ℝ := ((num i : ℤ):ℝ)/((dn i : ℤ):ℝ)

def berOK (num dn : ℕ → ℤ) (i : ℕ) : Prop :=
  (0 < (point (dn i*(2*((i:ℤ)+1)))).lo ∧ 0 < (point (dn i*(2*((i:ℤ)+1)))).hi) ∧
  (0 < (point (dn i)).lo ∧ 0 < (point (dn i)).hi)

instance (num dn : ℕ → ℤ) (i : ℕ) : Decidable (berOK num dn i) := by
  unfold berOK
  infer_instance

def reG (num dn : ℕ → ℤ) (y z0 lr : Grid) (p0 : ℕ → Grid) : Grid :=
  minus (minus (minus lr (gdiv z0 (point 2)))
    (gsum (fun i => gmul (bgG num dn i) (p0 i)) 90)) (gsum (h0 y) 512)

def imG (num dn : ℕ → ℤ) (y z1 li : Grid) (p1 : ℕ → Grid) : Grid :=
  minus (minus (minus li (gdiv z1 (point 2)))
    (gsum (fun i => gmul (bgG num dn i) (p1 i)) 90)) (gsum (h1 y) 512)

def trG (num dn : ℕ → ℤ) (y z0 z1 u0 : Grid) (p0 p1 : ℕ → Grid) : Grid :=
  plus (plus (plus z0 (gdiv u0 (point 2)))
    (gsum (fun i => gmul (bG num dn i) (minus (gmul (p0 i) z0) (gmul (p1 i) z1))) 90))
    (gsum (ht y) 512)

noncomputable def reR (num dn : ℕ → ℤ) (Y Lr : ℝ) : ℝ :=
  Lr-w0 Y 512/2-(∑ i ∈ range 90, bgR num dn i*(pR Y i).1)-(∑ m ∈ range 512, w0 Y m)

noncomputable def imR (num dn : ℕ → ℤ) (Y Li : ℝ) : ℝ :=
  Li-w1 Y 512/2-(∑ i ∈ range 90, bgR num dn i*(pR Y i).2)-(∑ m ∈ range 512, w1 Y m)

noncomputable def trR (num dn : ℕ → ℤ) (Y : ℝ) : ℝ :=
  w0 Y 512+wt Y 512/2
    +(∑ i ∈ range 90, bR num dn i*((pR Y i).1*w0 Y 512-(pR Y i).2*w1 Y 512))
    +(∑ m ∈ range 512, wt Y m)

theorem psiSound (num dn : ℕ → ℤ) (y z0 z1 u0 u1 lr li re im tr : Grid) (p0 p1 : ℕ → Grid)
    {Y Lr Li : ℝ} (hy : Encl y Y) (hLr : Encl lr Lr) (hLi : Encl li Li)
    (hber : ∀ i : Fin 90, berOK num dn i.val)
    (hpos : ∀ m : Fin 513, 0 < (den y m.val).lo ∧ 0 < (den y m.val).hi)
    (ez0 : z0 = h0 y 512) (ez1 : z1 = h1 y 512)
    (eu0 : u0 = ht y 512) (eu1 : u1 = plus (gmul z0 z1) (gmul z1 z0))
    (ep0 : p0 0 = u0) (ep1 : p1 0 = u1)
    (hstep : ∀ i : Fin 89, p0 (i.val+1) = minus (gmul (p0 i.val) u0) (gmul (p1 i.val) u1) ∧
      p1 (i.val+1) = plus (gmul (p0 i.val) u1) (gmul (p1 i.val) u0))
    (ere : re = reG num dn y z0 lr p0) (eim : im = imG num dn y z1 li p1)
    (etr : tr = trG num dn y z0 z1 u0 p0 p1) :
    Encl re (reR num dn Y Lr) ∧ Encl im (imR num dn Y Li) ∧ Encl tr (trR num dn Y) := by
  have hr := fun (m : ℕ) (hm : m < 513) => recipSound hy m (hpos ⟨m,hm⟩)
  have hz0 : Encl z0 (w0 Y 512) := by rw [ez0]; exact (hr 512 (by omega)).1
  have hz1 : Encl z1 (w1 Y 512) := by rw [ez1]; exact (hr 512 (by omega)).2.1
  have hu0 : Encl u0 (wt Y 512) := by rw [eu0]; exact (hr 512 (by omega)).2.2
  have hu1 : Encl u1 (w0 Y 512*w1 Y 512+w1 Y 512*w0 Y 512) := by
    rw [eu1]; exact plusSound (gmulSound hz0 hz1) (gmulSound hz1 hz0)
  have hp : ∀ i, i < 90 → Encl (p0 i) (pR Y i).1 ∧ Encl (p1 i) (pR Y i).2 := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [ep0,ep1]
      exact ⟨hu0,hu1⟩
    | succ n ih =>
      intro hn
      have a := ih (by omega)
      have s := hstep ⟨n, by omega⟩
      rw [s.1,s.2]
      exact ⟨minusSound (gmulSound a.1 hu0) (gmulSound a.2 hu1),
        plusSound (gmulSound a.1 hu1) (gmulSound a.2 hu0)⟩
  have hbg : ∀ i, i < 90 → Encl (bgG num dn i) (bgR num dn i) := fun i hi =>
    gdivSound (pointSound _) (pointSound _) (hber ⟨i,hi⟩).1
  have hb : ∀ i, i < 90 → Encl (bG num dn i) (bR num dn i) := fun i hi =>
    gdivSound (pointSound _) (pointSound _) (hber ⟨i,hi⟩).2
  have half : ∀ {a : Grid} {x : ℝ}, Encl a x → Encl (gdiv a (point 2)) (x/2) := by
    intro a x ha
    have h := gdivSound ha (pointSound 2) twoPos
    simpa only [Int.cast_ofNat] using h
  refine ⟨?_,?_,?_⟩
  · rw [ere]
    exact minusSound (minusSound (minusSound hLr (half hz0))
      (gsumSound (fun i => gmul (bgG num dn i) (p0 i)) (fun i => bgR num dn i*(pR Y i).1) 90
        (fun i hi => gmulSound (hbg i hi) (hp i hi).1)))
      (gsumSound (h0 y) (w0 Y) 512 (fun m hm => (hr m (by omega)).1))
  · rw [eim]
    exact minusSound (minusSound (minusSound hLi (half hz1))
      (gsumSound (fun i => gmul (bgG num dn i) (p1 i)) (fun i => bgR num dn i*(pR Y i).2) 90
        (fun i hi => gmulSound (hbg i hi) (hp i hi).2)))
      (gsumSound (h1 y) (w1 Y) 512 (fun m hm => (hr m (by omega)).2.1))
  · rw [etr]
    exact plusSound (plusSound (plusSound hz0 (half hu0))
      (gsumSound (fun i => gmul (bG num dn i) (minus (gmul (p0 i) z0) (gmul (p1 i) z1)))
        (fun i => bR num dn i*((pR Y i).1*w0 Y 512-(pR Y i).2*w1 Y 512)) 90
        (fun i hi => gmulSound (hb i hi)
          (minusSound (gmulSound (hp i hi).1 hz0) (gmulSound (hp i hi).2 hz1)))))
      (gsumSound (ht y) (wt Y) 512 (fun m hm => (hr m (by omega)).2.2))

end CRALP.BulkPsi
#print axioms CRALP.BulkPsi.gmulSound
#print axioms CRALP.BulkPsi.gdivSound
#print axioms CRALP.BulkPsi.gsumSound
#print axioms CRALP.BulkPsi.halfSound
#print axioms CRALP.BulkPsi.recipSound
#print axioms CRALP.BulkPsi.psiSound
