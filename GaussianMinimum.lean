import GaussianNormDescent
import PrimeCertificate
namespace PowerfulGaussian.Minimum
open PowerfulEuclid.Three
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem prime271 : Nat.Prime 271:=fromLucas 271 6 [⟨2,by decide⟩, ⟨3,by decide⟩, ⟨3,by decide⟩, ⟨3,by decide⟩, ⟨5,by decide⟩] (by decide +kernel)
private theorem prime95393 : Nat.Prime 95393:=fromLucas 95393 3 [⟨2,by decide⟩, ⟨2,by decide⟩, ⟨2,by decide⟩, ⟨2,by decide⟩, ⟨2,by decide⟩, ⟨11,by decide⟩, ⟨271,prime271⟩] (by decide +kernel)
private theorem prime190787 : Nat.Prime 190787:=fromLucas 190787 2 [⟨2,by decide⟩, ⟨95393,prime95393⟩] (by decide +kernel)
private theorem prime338837713 : Nat.Prime 338837713:=fromLucas 338837713 5 [⟨2,by decide⟩, ⟨2,by decide⟩, ⟨2,by decide⟩, ⟨2,by decide⟩, ⟨3,by decide⟩, ⟨37,by decide⟩, ⟨190787,prime190787⟩] (by decide +kernel)
private theorem prime97 : Nat.Prime 97:=fromLucas 97 5 [⟨2,by decide⟩, ⟨2,by decide⟩, ⟨2,by decide⟩, ⟨2,by decide⟩, ⟨2,by decide⟩, ⟨3,by decide⟩] (by decide +kernel)
private theorem prime137 : Nat.Prime 137:=fromLucas 137 3 [⟨2,by decide⟩, ⟨2,by decide⟩, ⟨2,by decide⟩, ⟨17,by decide⟩] (by decide +kernel)
private theorem prime4624573 : Nat.Prime 4624573:=fromLucas 4624573 2 [⟨2,by decide⟩, ⟨2,by decide⟩, ⟨3,by decide⟩, ⟨29,by decide⟩, ⟨97,prime97⟩, ⟨137,prime137⟩] (by decide +kernel)
private theorem prime73993169 : Nat.Prime 73993169:=fromLucas 73993169 3 [⟨2,by decide⟩, ⟨2,by decide⟩, ⟨2,by decide⟩, ⟨2,by decide⟩, ⟨4624573,prime4624573⟩] (by decide +kernel)
def one : SplitPrime:=⟨17,1,4,by decide,by decide,by decide⟩
def two : SplitPrime:=⟨73993169,988,8545,prime73993169,by decide,by decide⟩
def three : SplitPrime:=⟨338837713,4567,17832,prime338837713,by decide,by decide⟩
def factors:List SplitPrime:=[one,one,one,two,two,three,three]
def value:ℕ:=3088257489493360278725196965477359217
def table:List (ℕ×ℕ):=[(5738051528240369, 1757334505510552916), (25928003094086321, 1757152591025865724), (46114532018711089, 1756738722585136036), (182765759433698884, 1747814111017525681), (406602761210336561, 1709658353025390364), (426218494746902449, 1704873978987609796), (445777965061651441, 1699864552062561644), (576787132412719996, 1659992196781801649), (786011282376495409, 1571764534995689956), (804017687164448881, 1562630170008275084), (821917957127106929, 1553289529110836276), (849772986742248271, 1538227343566782076), (867389868291867919, 1528362622507491284), (940371787722201524, 1484573470849291121), (983764663508569924, 1456181505281958479), (1000430061929913836, 1444782745148996111), (1178368779594377359, 1303727160402289844), (1193269758377956751, 1290102621202659596)]
def primitive:List (ℕ×ℕ):=[(5738051528240369, 1757334505510552916), (182765759433698884, 1747814111017525681), (786011282376495409, 1571764534995689956), (940371787722201524, 1484573470849291121)]
def canon (z:ℤ×ℤ) : ℕ×ℕ:=(min z.1.natAbs z.2.natAbs,max z.1.natAbs z.2.natAbs)
def squarePair (z:ℕ×ℕ) : Bool:=decide (z.1.sqrt^2=z.1 ∧ z.2.sqrt^2=z.2)

theorem sorted_census {X Y:ℕ} (order:X≤Y) : X^2+Y^2=value ↔ (X,Y)∈table := by
  constructor
  · intro eq
    have size_eq:size factors=(value:ℤ):=by decide +kernel
    have e:norm ((X:ℤ),(Y:ℤ))=size factors:=by rw [size_eq];change (X:ℤ)^2+(Y:ℤ)^2=(value:ℤ);exact_mod_cast eq
    have h:=(forms_complete factors _).mp e
    have all_:(forms factors).all (fun z=>decide (canon z∈table))=true:=by decide +kernel
    have v:=of_decide_eq_true (List.all_eq_true.mp all_ _ h)
    simpa [canon,min_eq_left order,max_eq_right order] using v
  · intro h
    have all_:table.all (fun z=>decide (z.1^2+z.2^2=value))=true:=by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp all_ _ h)

theorem primitive_census {X Y:ℕ} (order:X≤Y) :
    X^2+Y^2=value ∧ X.Coprime Y ↔ (X,Y)∈primitive := by
  rw [sorted_census order]
  have eq:table.filter (fun z=>decide (z.1.Coprime z.2))=primitive:=by decide +kernel
  rw [←eq];simp

theorem number_of_representations :
    table.Nodup ∧ table.length=18 ∧ primitive.Nodup ∧ primitive.length=4 ∧
    (forms factors).eraseDups.length=144 := by decide +kernel

theorem sorted_fourth {x y:ℕ} (order:x≤y) :
    x^4+y^4=value ↔ x=427511122 ∧ y=1322049209 := by
  constructor
  · intro e
    have m:(x^2,y^2)∈table:=(sorted_census (Nat.pow_le_pow_left order 2)).mp (by
      convert e using 1;ring)
    have ok:squarePair (x^2,y^2)=true:=by simp [squarePair,Nat.sqrt_eq']
    have unique:table.filter squarePair=[(427511122^2,1322049209^2)]:=by decide +kernel
    have hit:=List.mem_filter.mpr ⟨m,ok⟩
    rw [unique,List.mem_singleton] at hit
    have X:=congrArg (fun z:ℕ×ℕ=>z.1.sqrt) hit
    have Y:=congrArg (fun z:ℕ×ℕ=>z.2.sqrt) hit
    exact ⟨by simpa only [Nat.sqrt_eq'] using X,by simpa only [Nat.sqrt_eq'] using Y⟩
  · rintro ⟨rfl,rfl⟩;decide +kernel

#print axioms sorted_census
#print axioms primitive_census
#print axioms number_of_representations
#print axioms sorted_fourth
end PowerfulGaussian.Minimum

