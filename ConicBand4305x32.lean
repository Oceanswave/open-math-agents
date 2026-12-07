import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve68881a0 : Chart := ⟨68881,13867740,11597329,17507553319179,580314820,65195296361113110,-5899379536618,-195544021,25651,-563509762389575109375,45962,-1009708615607565053101,311783,32,7⟩
private def box68881a0 := curve68881a0.asBox
private theorem pass68881a0 : window curve68881a0 box68881a0 qs29 0 8=true := by decide +kernel
private theorem no68881a0 {u v:ℤ} : ¬ Parameters curve68881a0 u v := by
  apply misses (b:=box68881a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass68881a0
private def shape68881o0 : Shape 68881:=primeShape curve68881a0 (by
  constructor
  · change Nat.Prime 68881;norm_num
  · decide +kernel) no68881a0
theorem viaConic68881 : PowerfulEuclid.Cube.Primitive.SquareGoal 68881:=squareGoal (by decide +kernel) (clearNorm 68881 68881 (by norm_num) (by decide) (by decide) [shape68881o0] (by decide +kernel))
private def curve68897a0 : Chart := ⟨68897,16996408,6177553,25731498999185191,188336928011716,105797043001549458592,2659548349625876,19466070207687,544925,5958721193565497464345302,-2515138,-27502878571072969971057511,311729,17,11⟩
private def box68897a0 := curve68897a0.asBox
private theorem pass68897a0 : window curve68897a0 box68897a0 qs29 0 12=true := by decide +kernel
private theorem no68897a0 {u v:ℤ} : ¬ Parameters curve68897a0 u v := by
  apply misses (b:=box68897a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass68897a0
private def shape68897o0 : Shape 68897:=primeShape curve68897a0 (by
  constructor
  · change Nat.Prime 68897;norm_num
  · decide +kernel) no68897a0
theorem viaConic68897 : PowerfulEuclid.Cube.Primitive.SquareGoal 68897:=squareGoal (by decide +kernel) (clearNorm 68897 68897 (by norm_num) (by decide) (by decide) [shape68897o0] (by decide +kernel))
private def curve68993a0 : Chart := ⟨68993,4041191,17665724,6399479102619982427869745,530289880718156788167829,6668115693533667424333609448,2928236859816387516908506,242646995201658096361555,13755966055,41971626520302577569572160365632010094,15214949306,46423215006746314445028856104718954123,311404,29,23⟩
private def box68993a0 := curve68993a0.asBox
private theorem pass68993a0 : window curve68993a0 box68993a0 qs29 0 24=true := by decide +kernel
private theorem no68993a0 {u v:ℤ} : ¬ Parameters curve68993a0 u v := by
  apply misses (b:=box68993a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤23 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass68993a0
private def shape68993o0 : Shape 68993:=primeShape curve68993a0 (by
  constructor
  · change Nat.Prime 68993;norm_num
  · decide +kernel) no68993a0
theorem viaConic68993 : PowerfulEuclid.Cube.Primitive.SquareGoal 68993:=squareGoal (by decide +kernel) (clearNorm 68993 68993 (by norm_num) (by decide) (by decide) [shape68993o0] (by decide +kernel))
private def curve69073a0 : Chart := ⟨69073,9621656,15394041,244635807379183915232124,23691854699936791508875,626082719333921766080301784,64593692487950596275557,6255602535670096308874,2848653827,470913867419570422193963683807459959,-4786486305,-791258929349143241761286576367061448,311133,20,16⟩
private def box69073a0 := curve69073a0.asBox
private theorem pass69073a0 : window curve69073a0 box69073a0 qs29 0 17=true := by decide +kernel
private theorem no69073a0 {u v:ℤ} : ¬ Parameters curve69073a0 u v := by
  apply misses (b:=box69073a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤16 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass69073a0
private def shape69073o0 : Shape 69073:=primeShape curve69073a0 (by
  constructor
  · change Nat.Prime 69073;norm_num
  · decide +kernel) no69073a0
theorem viaConic69073 : PowerfulEuclid.Cube.Primitive.SquareGoal 69073:=squareGoal (by decide +kernel) (clearNorm 69073 69073 (by norm_num) (by decide) (by decide) [shape69073o0] (by decide +kernel))
private def curve69233a0 : Chart := ⟨69233,18140951,1659544,5160528841,3590454697,13702295206036,-1541673672,-1072624463,-749,3066008706388125,64,-261982052348251,310594,22,18⟩
private def box69233a0 := curve69233a0.asBox
private theorem pass69233a0 : window curve69233a0 box69233a0 qs29 0 19=true := by decide +kernel
private theorem no69233a0 {u v:ℤ} : ¬ Parameters curve69233a0 u v := by
  apply misses (b:=box69233a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤18 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass69233a0
private def shape69233o0 : Shape 69233:=primeShape curve69233a0 (by
  constructor
  · change Nat.Prime 69233;norm_num
  · decide +kernel) no69233a0
theorem viaConic69233 : PowerfulEuclid.Cube.Primitive.SquareGoal 69233:=squareGoal (by decide +kernel) (clearNorm 69233 69233 (by norm_num) (by decide) (by decide) [shape69233o0] (by decide +kernel))
private def curve69313a0 : Chart := ⟨69313,18077831,2488356,1916934903503668134423392,524979997088804794203125,7512580219022990127111359097,-106132256254094900334589,-29065833940143710156147,13518978979,-5623064265247281273796495951922463939,4426543761,-1841170112010453925326427711108887782,310325,21,10⟩
private def box69313a0 := curve69313a0.asBox
private theorem pass69313a0 : window curve69313a0 box69313a0 qs29 0 11=true := by decide +kernel
private theorem no69313a0 {u v:ℤ} : ¬ Parameters curve69313a0 u v := by
  apply misses (b:=box69313a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass69313a0
private def shape69313o0 : Shape 69313:=primeShape curve69313a0 (by
  constructor
  · change Nat.Prime 69313;norm_num
  · decide +kernel) no69313a0
theorem viaConic69313 : PowerfulEuclid.Cube.Primitive.SquareGoal 69313:=squareGoal (by decide +kernel) (clearNorm 69313 69313 (by norm_num) (by decide) (by decide) [shape69313o0] (by decide +kernel))
private def ws : Array ℕ:=#[0,0,3,7,5,3,23,0,3,5,7,3,0,59,3,13,47,3,263,5,3,19,0,3,5,29,3,0,13,3,139,7]
private def accepted : List ℕ:=[68881,68897,68993,69073,69233,69313]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(4305+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange4305 {b : ℕ} (lo : 68881≤b) (hi : b<69393) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-4305,by omega⟩
  have eq : 16*(4305+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
  · exact viaConic68881
  · exact viaConic68897
  · exact viaConic68993
  · exact viaConic69073
  · exact viaConic69233
  · exact viaConic69313
#print axioms conicRange4305
end PrimeQuartic191889.AllSmall
