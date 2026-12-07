import FuelSieve
namespace PowerfulEuclid.PrimeFactorBound
open PowerfulEuclid.Three PowerfulCRT

def H := 1325648472
def N := 3088257489493360278725196965477359217
def squareQuotient (v h : ℕ) := h≠0 && decide (h^3∣v ∧ (Nat.sqrt (v/h^3))^2=v/h^3)
def scan (B p t : ℕ) : Bool :=
  match descend H 96 ⟨p^3,t,1,0,1⟩ with
  | none=>true
  | some f=>
    if f.s=1 ∧ 0<f.a ∧ f.a<f.u ∧ f.u≤H ∧ f.a.Coprime f.u then
      let w:=f.a^4+f.u^4
      if w<N then (List.range (B/p+1)).any (squareQuotient (w/p^3)) else false
    else false

def check (B p v : ℕ) := if 1<v ∧ v<p ∧ v∣p then true else
  let row : RootData := ⟨p,v⟩
  decide (2*H^2<p^3 ∧ p^3∣v^4+1) && !(row.rs.any (scan B p))

def Excludes (B p : ℕ) := ∀ b k x y : ℕ,b≤B → p∣b → 0<x → x<y → y≤H → x.Coprime y →
    x^4+y^4=b^3*k^2 → x^4+y^4<N → False

theorem sound {B p v : ℕ} (prime : p.Prime) (p2 : 2<p) (tested : check B p v=true) : Excludes B p := by
  have good : ¬(1<v ∧ v<p ∧ v∣p) := by
    rintro ⟨a,b,dv⟩
    rcases (Nat.dvd_prime prime).mp dv with h|h <;> omega
  simp only [check,if_neg good,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at tested
  obtain ⟨⟨big,lift⟩,clear⟩:=tested
  let z : RootData := ⟨p,v⟩
  have ok : z.ok=true := by
    change decide (p.Prime ∧ p≠2 ∧ p^3∣v^4+1)=true
    exact decide_eq_true ⟨prime,by omega,lift⟩
  intro b k x y cap div xp xy yh cop eq small
  have larger : H<p^3 := (show H≤2*H^2 by decide).trans_lt big
  have divides : p^3∣x^4+y^4 := eq ▸ (pow_dvd_pow_of_dvd div 3).trans (dvd_mul_right _ _)
  obtain ⟨t,ht,sg,ax,uy⟩:=all_large larger big (z.cover ok) divides cop ⟨xp,xy.le.trans yh⟩ ⟨xp.trans xy,yh⟩
  have no : scan B p t=false:=Bool.eq_false_iff.mpr ((List.any_eq_false.mp clear) t ht)
  cases hit : descend H 96 ⟨p^3,t,1,0,1⟩ with
  | none=>simp [scan,hit] at no
  | some f=>
    have frame:=descend_correct _ _ _ hit
    rw [frame] at sg ax uy
    have hpos:=Nat.pos_of_ne_zero (show b≠0 by rintro rfl;simp at eq;nlinarith [Nat.pow_pos xp (n:=4)])
    obtain ⟨h,bh⟩:=div
    have hp : 0<h := by rw [bh] at hpos;exact Nat.pos_of_mul_pos_left hpos
    have hh : h≤B/p := (Nat.le_div_iff_mul_le prime.pos).mpr (by simpa [Nat.mul_comm] using bh ▸ cap)
    have exact_ : (x^4+y^4)/p^3=h^3*k^2 := by rw [eq,bh,mul_pow,Nat.mul_assoc,Nat.mul_div_cancel_left _ (pow_pos prime.pos _)]
    have sample : squareQuotient ((x^4+y^4)/p^3) h=true := by
      simp [squareQuotient,exact_,hp.ne',Nat.mul_div_cancel_left _ (pow_pos hp 3)]
    have witness := List.any_eq_true.mpr ⟨h,List.mem_range.mpr (show h<B/p+1 by omega),sample⟩
    simp [scan,hit,←ax,←uy,sg,xp,xy,yh,cop,small,witness] at no

def band (B base : ℕ) (vs : List ℕ) := vs.zipIdx.all fun (v,i)=>check B (8*(base+i)+1) v

theorem in_band {B base p : ℕ} {vs : List ℕ} (pass : band B base vs=true) (prime : p.Prime)
    (p2 : 2<p) (mod : p%8=1) (lower : base≤p/8) (upper : p/8<base+vs.length) : Excludes B p := by
  let i:=p/8-base
  have il : i<vs.length:=by dsimp [i];omega
  have member : (vs[i],i)∈vs.zipIdx := by
    exact List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem il)
  have eq : 8*(base+i)+1=p := by dsimp [i];omega
  have ok:=List.all_eq_true.mp pass _ member
  change check B (8*(base+i)+1) vs[i]=true at ok
  rw [eq] at ok
  exact sound prime p2 ok
end PowerfulEuclid.PrimeFactorBound
