import PrimeFactorBound
namespace PowerfulEuclid.PrimeFactorBound
open PowerfulEuclid.Three PowerfulCRT

/-- A divisor of the squarefree part can be composite. All the projective slopes
modulo its cube and all bounded square quotients suffice. -/
theorem exclude_modulus {B D : ℕ} {roots : List ℕ} (positive : 0<D)
    (big : 2*H^2<D^3) (cover : Covers (D^3) roots) (clear : roots.any (scan B D)=false) :
    Excludes B D := by
  intro b k x y cap div xp xy yh cop eq small
  have larger : H<D^3 := (show H≤2*H^2 by decide).trans_lt big
  have divides : D^3∣x^4+y^4 := eq ▸ (pow_dvd_pow_of_dvd div 3).trans (dvd_mul_right _ _)
  obtain ⟨t,ht,sg,ax,uy⟩:=all_large larger big (cover) divides cop ⟨xp,xy.le.trans yh⟩ ⟨xp.trans xy,yh⟩
  have no : scan B D t=false:=Bool.eq_false_iff.mpr ((List.any_eq_false.mp clear) t ht)
  cases hit : descend H 96 ⟨D^3,t,1,0,1⟩ with
  | none=>simp [scan,hit] at no
  | some f=>
    have frame:=descend_correct _ _ _ hit
    rw [frame] at sg ax uy
    have hpos:=Nat.pos_of_ne_zero (show b≠0 by rintro rfl;simp at eq;nlinarith [Nat.pow_pos xp (n:=4)])
    obtain ⟨h,bh⟩:=div
    have hp : 0<h := by rw [bh] at hpos;exact Nat.pos_of_mul_pos_left hpos
    have hh : h≤B/D := (Nat.le_div_iff_mul_le positive).mpr (by simpa [Nat.mul_comm] using bh ▸ cap)
    have exact_ : (x^4+y^4)/D^3=h^3*k^2 := by rw [eq,bh,mul_pow,Nat.mul_assoc,Nat.mul_div_cancel_left _ (pow_pos positive _)]
    have sample : squareQuotient ((x^4+y^4)/D^3) h=true := by
      simp [squareQuotient,exact_,hp.ne',Nat.mul_div_cancel_left _ (pow_pos hp 3)]
    have witness := List.any_eq_true.mpr ⟨h,List.mem_range.mpr (show h<B/D+1 by omega),sample⟩
    simp [scan,hit,←ax,←uy,sg,xp,xy,yh,cop,small,witness] at no

def pairCheck (B : ℕ) (a c : RootData) :=
  let d:=a.p*c.p
  let roots:=compose (a.p^3) (c.p^3) a.rs c.rs
  decide (a.p≠2 ∧ c.p≠2 ∧ a.p^3∣a.lift^4+1 ∧ c.p^3∣c.lift^4+1 ∧ a.p.Coprime c.p ∧ 2*H^2<d^3) && !(roots.any (scan B d))

theorem pair_sound {B : ℕ} {a c : RootData} (ap : a.p.Prime) (cp : c.p.Prime) (test : pairCheck B a c=true) : Excludes B (a.p*c.p) := by
  simp only [pairCheck,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at test
  obtain ⟨⟨a2,c2,al,cl,cop,big⟩,clear⟩:=test
  have aa : a.ok=true:=decide_eq_true ⟨ap,a2,al⟩
  have cc : c.ok=true:=decide_eq_true ⟨cp,c2,cl⟩
  apply exclude_modulus (Nat.mul_pos ap.pos cp.pos) big _ clear
  rw [Nat.mul_pow]
  exact compose_cover (pow_pos ap.pos _) (pow_pos cp.pos _) ((cop.pow_left _).pow_right _)
    (a.cover aa) (c.cover cc)

def withFactor (B : ℕ) (a : RootData) (q v : ℕ) := if 1<v ∧ v<q ∧ v∣q then true else pairCheck B a ⟨q,v⟩

def pairBand (B : ℕ) (a : RootData) (base : ℕ) (vs : List ℕ) :=
  vs.zipIdx.all fun (v,i)=>withFactor B a (8*(base+i)+1) v

theorem in_pair_band {B base q : ℕ} {a : RootData} {vs : List ℕ} (passed : pairBand B a base vs=true)
    (first : a.p.Prime) (prime : q.Prime) (mod : q%8=1) (lo : base≤q/8) (hi : q/8<base+vs.length) : Excludes B (a.p*q) := by
  let i:=q/8-base
  have il : i<vs.length:=by dsimp [i];omega
  have member : (vs[i],i)∈vs.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem il)
  have eq : 8*(base+i)+1=q := by dsimp [i];omega
  have ok:=List.all_eq_true.mp passed _ member
  change withFactor B a (8*(base+i)+1) vs[i]=true at ok
  rw [eq] at ok
  have no : ¬(1<vs[i] ∧ vs[i]<q ∧ vs[i]∣q) := by
    rintro ⟨x,y,dvd⟩
    rcases (Nat.dvd_prime prime).mp dvd with h|h <;> omega
  simp only [withFactor,if_neg no] at ok
  exact pair_sound first prime ok
end PowerfulEuclid.PrimeFactorBound
