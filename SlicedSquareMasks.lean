import MaskedSquareSearch
open private PowerfulEuclid.span_mem from SmallBox
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT

def regionL (f : Frame) : ℤ:=if f.s=1 then 1 else -(H:ℤ)
def regionR (f : Frame) : ℤ:=if f.s=1 then H else -1

def nlo (D : ℕ) (f : Frame) : ℤ:=ceil ((f.u:ℤ)-f.a*regionR f) (D^3)
def nhi (D : ℕ) (f : Frame) : ℤ:=((f.u:ℤ)*H-f.a*regionL f)/(D^3)

def onRow (ts : Tables) (D : ℕ) (f : Frame) (n : ℤ) := maskedRow ts D f n
  (max (ceil (1-(f.b:ℤ)*n) f.a) (ceil (regionL f+f.v*n) f.u))
  (min (((H:ℤ)-f.b*n)/f.a) ((regionR f+f.v*n)/f.u))

def zone (ts : Tables) (D : ℕ) (f : Frame) (l u : ℤ) := (span l u).any (onRow ts D f)

theorem zone_clear {ts : Tables} {D : ℕ} {f : Frame} {l u n : ℤ}
    (h : zone ts D f l u=false) (lo : l≤n) (hi : n≤u) : onRow ts D f n=false :=
  Bool.eq_false_iff.mpr ((List.any_eq_false.mp h) n (PowerfulEuclid.span_mem.mpr ⟨lo,hi⟩))

theorem clear_frame {ps : List ℕ} {ts : Tables} {D T t : ℕ} {f : Frame} {l u : ℤ}
    (found : descend T 96 ⟨D^3,t,1,0,1⟩=some f) (table : make ps D f=ts)
    (lo : l≤nlo D f) (hi : nhi D f≤u)
    (good : ∀ n : ℤ,l≤n → n≤u → onRow ts D f n=false) : slope ps D T t=false := by
  rw [slope,found]
  apply List.any_eq_false.mpr
  intro n hn
  obtain ⟨h1,h2⟩:=PowerfulEuclid.span_mem.mp hn
  have left : l≤n:=lo.trans h1
  have right : n≤u:=h2.trans hi
  have value:=good n left right
  rw [←table] at value
  exact Bool.eq_false_iff.mp value

theorem via_roots {ps : List ℕ} {D T : ℕ} {roots : List ℕ} (pos : ∀ p∈ps,0<p)
    (tp : 0<T) (lt : T<D^3) (cover : Covers (D^3) roots)
    (ok : ∀ t∈roots,slope ps D T t=false) : SquareGoal D :=
  certify pos tp lt cover (List.any_eq_false.mpr (fun t ht=>Bool.eq_false_iff.mp (ok t ht)))
end PowerfulEuclid.Cube.Primitive.Masks
