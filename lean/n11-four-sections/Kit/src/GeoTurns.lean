import GeoProjection

noncomputable section
namespace S11.Trial.Arc
variable {n i j l h g : ℕ} {A B R : Box} {a b : Tile} {over : Bool}

theorem spread (hn : 0 < n) (hi : i ≤ n) (hj : j ≤ n) :
    (width n i j:ℝ) ≤ (D n i:ℝ)*(1000000*fee (arg n i) (arg n j)) := by
  have di := pos hn i
  have dj := pos hn j
  have up : 0 < D n j := by unfold D;positivity
  have de : det (arg n i) (arg n j) =
      ((X n i:ℝ)*Y n j - (Y n i:ℝ)*X n j) / ((D n i:ℝ)*D n j) := by
    rw [det,lin,(divides hn hi).1,(divides hn hi).2,(divides hn hj).1,(divides hn hj).2]
    field_simp
    ring
  have dt : dot (arg n i) (arg n j) =
      ((X n i:ℝ)*X n j + (Y n i:ℝ)*Y n j) / ((D n i:ℝ)*D n j) := by
    rw [dot,lin,(divides hn hi).1,(divides hn hi).2,(divides hn hj).1,(divides hn hj).2]
    field_simp
  change (((1000000*(X n i*X n j + Y n i*Y n j + (X n i*Y n j - Y n i*X n j)
    + (Y n i*X n j - X n i*Y n j))/D n j):ℕ):ℝ) ≤ _
  apply (floor_div _ _ up).trans
  rw [fee,abs_of_nonneg (dot_nn (lo n i) (Arc.hi hn hi) (lo n j) (Arc.hi hn hj)),
      dt,de,abs_div,abs_of_pos (mul_pos di dj)]
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_add,add_assoc _ (((X n i*Y n j-Y n i*X n j):ℕ):ℝ),subAbs]
  push_cast
  field_simp
  linarith

def base (n i l h : ℕ) (over : Bool) : ℕ :=
   if over then 1000000*D n i else
     (1000000*D n i + min (width n i l) (width n i h))/2

theorem base_le (hn : 0 < n) (ui : i ≤ n) (ul : l ≤ n) (uh : h ≤ n) (over : Bool) :
    (base n i l h over:ℝ) ≤ (D n i:ℝ)*feeBase (arg n i) (arg n l) (arg n h) over := by
  cases over with
  | true =>
    simp [base,feeBase,mul_comm]
  | false =>
    simp only [base,Bool.false_eq_true,if_false,feeBase]
    apply (floor_div _ 2 (by decide)).trans
    have left : ((min (width n i l) (width n i h):ℕ):ℝ) ≤ width n i l :=
      by exact_mod_cast min_le_left (width n i l) (width n i h)
    have right : ((min (width n i l) (width n i h):ℕ):ℝ) ≤ width n i h :=
      by exact_mod_cast min_le_right (width n i l) (width n i h)
    have bound : ((min (width n i l) (width n i h):ℕ):ℝ) ≤
        (D n i:ℝ)*(1000000 * min (fee (arg n i) (arg n l)) (fee (arg n i) (arg n h))) := by
      rcases le_total (fee (arg n i) (arg n l)) (fee (arg n i) (arg n h)) with e|e
      · rw [min_eq_left e];exact left.trans (spread hn ui ul)
      rw [min_eq_right e];exact right.trans (spread hn ui uh)
    rw [Nat.cast_add,Nat.cast_mul]
    norm_num only [Nat.cast_ofNat]
    linarith only [bound]

def loss (n i g : ℕ) := (1000000*D n i*g*g+2*n*n-1)/(2*n*n)

theorem loss_le (hn : 0<n) (i g : ℕ) :
    (D n i:ℝ)*(500000*(arg n g)^2) ≤ (loss n i g:ℝ) := by
  apply le_trans _ (ceil_div (1000000*D n i*g*g) (2*n*n) (by positivity))
  unfold arg
  push_cast
  field_simp
  linarith

theorem height_le (hn : 0 < n) (ui : i ≤ n) (ul : l ≤ n) (uh : h ≤ n)
    (ug : g ≤ n) (over : Bool) :
    (height n i l h g over:ℝ) ≤ (D n i:ℝ)*demand (arg n i) (arg n l) (arg n h) (arg n g) over := by
  change (((base n i l h over - loss n i g : ℕ)):ℝ) ≤ _
  rcases le_total (loss n i g) (base n i l h over) with a|a
  · rw [Nat.cast_sub a,demand]
    linarith only [base_le hn ui ul uh over,loss_le hn i g]
  rw [Nat.sub_eq_zero_of_le a,Nat.cast_zero]
  apply mul_nonneg (pos hn i).le
  have f : 0 ≤ min (fee (arg n i) (arg n l)) (fee (arg n i) (arg n h)) := by
    unfold fee;positivity
  have v : (arg n g)^2 ≤ 1 := by nlinarith [lo n g,hi hn ug]
  unfold demand feeBase
  split <;> linarith

def edge (n i l h g : ℕ) (over : Bool) (x y : ℝ) : Prop :=
   (height n i l h g over:ℝ) ≤ X n i*x+Y n i*y

theorem edge_of {over : Bool} {x y : ℝ} (hn : 0<n) (ui : i≤n) (ul : l ≤ n) (uh : h ≤ n)
    (ug : g ≤ n)
    (z : demand (arg n i) (arg n l) (arg n h) (arg n g) over ≤ lin (arg n i) x y) :
    edge n i l h g over x y := by
  unfold edge
  rw [← dual hn ui]
  exact (height_le hn ui ul uh ug over).trans (mul_le_mul_of_nonneg_left z (pos hn i).le)

theorem band (hn : 0<n) (u : a.band n i j) : arg n i ≤ a.p ∧ a.p ≤ arg n j := by
  unfold arg
  rw [div_le_iff₀ (by positivity : 0<(n:ℝ)),le_div_iff₀ (by positivity : 0<(n:ℝ))]
  rw [mul_comm a.p]
  exact u

theorem arg_le (hn : 0<n) (le : i ≤ j) : arg n i ≤ arg n j := by
  unfold arg
  exact div_le_div_of_nonneg_right (by exact_mod_cast le) (by positivity)
  
theorem edge_cover {over : Bool} {x y : ℝ}
    (hn : 0<n) (ij : i<j) (jn : j≤n) (lh : l<h) (hn' : h≤n)
    (side : over = false → j≤l ∨ h≤i)
    (ua : a.band n i j) (ub : b.band n l h)
    (test : 500000 * (1+fee a.p b.p) ≤ lin a.p x y) :
    edge n i l h (j-i) over x y ∨ edge n j l h (j-i) over x y := by
  have out : over=false → arg n j ≤ arg n l ∨ arg n h ≤ arg n i :=
    fun e => (side e).imp (arg_le hn) (arg_le hn)
  have g : arg n j-arg n i=arg n (j-i) := by
    unfold arg
    rw [Nat.cast_sub ij.le, sub_div]
  obtain ⟨a1,a2⟩ := band hn ua
  obtain ⟨b1,b2⟩ := band hn ub
  have e := project (lo _ _) (hi hn jn) (ld hn ij) a1 a2 (lo _ _) (ld hn lh)
    (hi hn hn') b1 b2 out test
  rw [g] at e
  have t := lh.le.trans hn'
  have le := (Nat.sub_le j i).trans jn
  exact e.imp (edge_of hn (ij.le.trans jn) t hn' le) (edge_of hn jn t hn' le)

def axes (p q x y : ℝ) : Prop := 500000*(1+fee p q) ≤ |lin p x y| ∨
      500000*(1+fee p q) ≤ |lin p y (-x)|

theorem axes_of (w : onAxes a b) : axes a.p b.p (a.x-b.x) (a.y-b.y) := by
  unfold onAxes at w
  unfold axes fee dot det lin C S
  simpa only [Tile.c,Tile.s,mul_neg,sub_eq_add_neg,add_assoc] using w

theorem axes_flip {p q x y : ℝ} (w : axes p q (-x) (-y)) : axes p q x y := by
  have e : lin p (-x) (-y) = -lin p x y := by unfold lin;ring
  have f : lin p (-y) (- -x) = -lin p y (-x) := by unfold lin;ring
  unfold axes at w ⊢
  rwa [e,f,abs_neg,abs_neg] at w

def turns (p q : ℝ) (x y : ℝ) : Prop :=
  500000*(1+fee p q) ≤ lin p x y ∨
  500000*(1+fee p q) ≤ lin p y (-x) ∨
  500000*(1+fee p q) ≤ lin p (-x) (-y) ∨
  500000*(1+fee p q) ≤ lin p (-y) x

theorem turns_of {p q x y : ℝ} (w : axes p q x y) : turns p q x y := by
  unfold axes at w
  unfold turns
  have neg (r s : ℝ) : lin p (-r) (-s) = -lin p r s := by unfold lin;ring
  have rev : lin p (-y) x = -lin p y (-x) := by unfold lin;ring
  rw [neg x y,rev]
  rw [le_abs,le_abs] at w
  rcases w with (u|u)|(u|u)
  · exact .inl u
  · exact .inr (.inr (.inl (by linarith only [u])))
  · exact .inr (.inl u)
  · exact .inr (.inr (.inr (by linarith only [u])))


def options (n i l h g : ℕ) (over : Bool) (x y : ℝ) : Prop :=
  edge n i l h g over x y ∨ edge n i l h g over y (-x) ∨
  edge n i l h g over (-x) (-y) ∨ edge n i l h g over (-y) x

theorem selected {x y : ℝ} (hn : 0<n) (ij : i<j) (jn : j≤n) (lh : l<h) (hn' : h≤n)
    (side : over = false → j≤l ∨ h≤i)
    (ua : a.band n i j) (ub : b.band n l h)
    (ok : axes a.p b.p x y) :
    options n i l h (j-i) over x y ∨ options n j l h (j-i) over x y := by
  obtain p|p|p|p := turns_of ok
  · exact (edge_cover hn ij jn lh hn' side ua ub p).imp
      (fun v => .inl v) (fun v => .inl v)
  · exact (edge_cover hn ij jn lh hn' side ua ub p).imp
      (fun v => .inr (.inl v)) (fun v => .inr (.inl v))
  · exact (edge_cover hn ij jn lh hn' side ua ub p).imp
      (fun v => .inr (.inr (.inl v))) (fun v => .inr (.inr (.inl v)))
  · exact (edge_cover hn ij jn lh hn' side ua ub p).imp
      (fun v => .inr (.inr (.inr v))) (fun v => .inr (.inr (.inr v)))

end S11.Trial.Arc
