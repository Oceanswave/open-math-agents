import QuarticResidueMasks
namespace PowerfulEuclid.Cube.Primitive.Masks

def align (p seed : ℕ) (l : ℤ) (sz : ℕ) :=
  let r:=res p l
  repeatMask p seed (((sz+r)/p).log2+1) >>> r

theorem align_bit {p seed i sz : ℕ} {l : ℤ} (hp : 0<p) (hi : i<sz)
    (yes : seed.testBit (res p (l+i))=true) : (align p seed l sz).testBit i=true := by
  let r:=res p l
  have mod : (r+i)%p=res p (l+i) := by
    apply Int.ofNat_inj.mp
    rw [res,Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hp.ne' : (p:ℤ)≠0))]
    push_cast
    exact ((res_mod hp l).add_right (i:ℤ)).eq
  rw [align,Nat.testBit_shiftRight]
  apply repeat_bit _ (mod ▸ yes)
  have upper : sz+r < 2^(((sz+r)/p).log2+1)*p :=
    (Nat.div_lt_iff_lt_mul hp).mp Nat.lt_log2_self
  rw [Nat.mul_comm] at upper
  change r+i < p*2^(((sz+r)/p).log2+1)
  omega

abbrev Tables:=List (ℕ × Array ℕ)
def make (ps : List ℕ) (D : ℕ) (f : Frame) : Tables:=ps.map fun p=>(p,table D p f)
def row (n l : ℤ) (sz : ℕ) : Tables→ℕ
  | []=>2^sz-1
  | (p,a)::ts=>align p (a[res p n]!) l sz &&& row n l sz ts

theorem row_bit {ps : List ℕ} {f : Frame} {n l : ℤ} {sz i D k : ℕ}
    (positive : ∀ p∈ps,0<p) (hi : i<sz) (eq : form f (l+i) n = (D:ℤ)^3*(k:ℤ)^2) :
    (row n l sz (make ps D f)).testBit i=true := by
  induction ps with
  | nil=>simp [make,row,hi]
  | cons p ps ih=>
    simp only [make,List.map_cons,row,Nat.testBit_and,Bool.and_eq_true]
    exact ⟨align_bit (positive p (by simp)) hi (residue_bit (positive p (by simp)) eq),
      ih (fun q h=>positive q (by simp [h]))⟩

def maskedRow (ts : Tables) (D : ℕ) (f : Frame) (n l u : ℤ) :=
  let size:=(u-l+1).toNat
  let mask:=row n l size ts
  scan (fun i=>sample D f (l+i) n) (size.log2+1) 0 mask

theorem maskedRow_hit {ps : List ℕ} {D k : ℕ} {f : Frame} {m n l u : ℤ}
    (positive : ∀ p∈ps,0<p) (lo : l ≤ m) (hi : m≤u) (eq : form f m n=(D:ℤ)^3*(k:ℤ)^2)
    (hit : sample D f m n=true) : maskedRow (make ps D f) D f n l u=true := by
  let i:=(m-l).toNat
  let size:=(u-l+1).toNat
  have nat : l+(i:ℤ)=m:=by dsimp [i];omega
  have cap : i<size:=by dsimp [i,size];omega
  apply scan_hit (i:=i)
  · exact row_bit positive cap (nat ▸ eq)
  · exact cap.trans Nat.lt_log2_self
  · simpa [nat] using hit
#print axioms maskedRow_hit
end PowerfulEuclid.Cube.Primitive.Masks
