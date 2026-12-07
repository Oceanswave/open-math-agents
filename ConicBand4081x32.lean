import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve65393a0 : Chart := ⟨65393,3477436,16356769,407115803,13250,759068621168,-70146821,-2283,-3,392366866897,559,-73111026198474,324175,53,7⟩
private def box65393a0 := curve65393a0.asBox
private theorem pass65393a0 : window curve65393a0 box65393a0 qs29 0 8=true := by decide +kernel
private theorem no65393a0 {u v:ℤ} : ¬ Parameters curve65393a0 u v := by
  apply misses (b:=box65393a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass65393a0
private def shape65393o0 : Shape 65393:=primeShape curve65393a0 (by
  constructor
  · change Nat.Prime 65393;norm_num
  · decide +kernel) no65393a0
theorem viaConic65393 : PowerfulEuclid.Cube.Primitive.SquareGoal 65393:=squareGoal (by decide +kernel) (clearNorm 65393 65393 (by norm_num) (by decide) (by decide) [shape65393o0] (by decide +kernel))
private def shape65473o0 : Shape 65473:=badShape 65473 233 9152639 14031864 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def curve65473a0 : Chart := ⟨65473,12300056,11374209,21619970797695571527841882913443079275390957,3601766589361870155643256119595899744978420,61792752227921289198794950888207101346788754668,-4986600902060889952755071131925295612524629,-830739906708803575903827042322601977801647,-15356575466387805908,218867574741107326220125017093492246181079922787353202774186648697,119199025753953617213,-1698868457708772161461015935903463297116526713367849304690947415745,323878,54,5⟩
private def box65473a0 := curve65473a0.asBox
private theorem pass65473a0 : window curve65473a0 box65473a0 qs29 0 6=true := by decide +kernel
private theorem no65473a0 {u v:ℤ} : ¬ Parameters curve65473a0 u v := by
  apply misses (b:=box65473a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass65473a0
private def curve65473a1 : Chart := ⟨65473,12300056,11374209,111460714374074925123806316288064381775603348297036538941655716925693,18568733548046222910967270481453682558808657998322666774830563481076,318569547152137575157520741555408511549336640577320145484127974441460292,34231360527260006088329280713577754984544057106875723562834979413914,5702753801528141255176626413485933085382593528756850439267281891005,88769703797840546369848626399511,8685030886227702236929743297712418752685587772696927129942881908829763917608044067958311792111747032389,120986494806139375808351008136283,11837050246339895052648348759636231018268842428391085798908231054214364335188202680666403324001480734826,323878,18,17⟩
private def box65473a1 := curve65473a1.asBox
private theorem pass65473a1 : window curve65473a1 box65473a1 qs29 0 18=true := by decide +kernel
private theorem no65473a1 {u v:ℤ} : ¬ Parameters curve65473a1 u v := by
  apply misses (b:=box65473a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤17 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass65473a1
private def shape65473o1 : Shape 65473:=doubleShape curve65473a0 curve65473a1 233 281 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no65473a0 no65473a1
theorem viaConic65473 : PowerfulEuclid.Cube.Primitive.SquareGoal 65473:=squareGoal (by decide +kernel) (clearNorm 65473 233 (by norm_num) (by decide) (by decide) [shape65473o0,shape65473o1] (by decide +kernel))
private def curve65521a0 : Chart := ⟨65521,14674231,8120880,4270585335984980,117235501690131,16102602009986887153,263459469290989,7232451907022,564660,560931063281525941363759,357401,355040773116354360091646,323700,26,8⟩
private def box65521a0 := curve65521a0.asBox
private theorem pass65521a0 : window curve65521a0 box65521a0 qs29 0 9=true := by decide +kernel
private theorem no65521a0 {u v:ℤ} : ¬ Parameters curve65521a0 u v := by
  apply misses (b:=box65521a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass65521a0
private def shape65521o0 : Shape 65521:=primeShape curve65521a0 (by
  constructor
  · change Nat.Prime 65521;norm_num
  · decide +kernel) no65521a0
theorem viaConic65521 : PowerfulEuclid.Cube.Primitive.SquareGoal 65521:=squareGoal (by decide +kernel) (clearNorm 65521 65521 (by norm_num) (by decide) (by decide) [shape65521o0] (by decide +kernel))
private def curve65537a0 : Chart := ⟨65537,16776448,196607,5284807,645248,21452898784,-2207930,-269577,1,-8962767952,-100,896276795201,323640,37,4⟩
private def box65537a0 := curve65537a0.asBox
private theorem pass65537a0 : window curve65537a0 box65537a0 qs29 0 5=true := by decide +kernel
private theorem no65537a0 {u v:ℤ} : ¬ Parameters curve65537a0 u v := by
  apply misses (b:=box65537a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass65537a0
private def shape65537o0 : Shape 65537:=primeShape curve65537a0 (by
  constructor
  · change Nat.Prime 65537;norm_num
  · decide +kernel) no65537a0
theorem viaConic65537 : PowerfulEuclid.Cube.Primitive.SquareGoal 65537:=squareGoal (by decide +kernel) (clearNorm 65537 65537 (by norm_num) (by decide) (by decide) [shape65537o0] (by decide +kernel))
private def curve65617a0 : Chart := ⟨65617,16715008,1768743,4410413150464,1285162119,18030972818852848,1937061785801,564445630,1296,10263331563911706053,-126941,-1005275904363052375057,323344,52,3⟩
private def box65617a0 := curve65617a0.asBox
private theorem pass65617a0 : window curve65617a0 box65617a0 qs29 0 4=true := by decide +kernel
private theorem no65617a0 {u v:ℤ} : ¬ Parameters curve65617a0 u v := by
  apply misses (b:=box65617a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass65617a0
private def shape65617o0 : Shape 65617:=primeShape curve65617a0 (by
  constructor
  · change Nat.Prime 65617;norm_num
  · decide +kernel) no65617a0
theorem viaConic65617 : PowerfulEuclid.Cube.Primitive.SquareGoal 65617:=squareGoal (by decide +kernel) (clearNorm 65617 65617 (by norm_num) (by decide) (by decide) [shape65617o0] (by decide +kernel))
private def curve65633a0 : Chart := ⟨65633,12131404,11642839,21613324616,7913234375,30410088861418,5842397065,2139062736,137,1126179842211660,-1422,-11689253544707887,323285,27,24⟩
private def box65633a0 := curve65633a0.asBox
private theorem pass65633a0 : window curve65633a0 box65633a0 qs29 0 25=true := by decide +kernel
private theorem no65633a0 {u v:ℤ} : ¬ Parameters curve65633a0 u v := by
  apply misses (b:=box65633a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤24 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass65633a0
private def shape65633o0 : Shape 65633:=primeShape curve65633a0 (by
  constructor
  · change Nat.Prime 65633;norm_num
  · decide +kernel) no65633a0
theorem viaConic65633 : PowerfulEuclid.Cube.Primitive.SquareGoal 65633:=squareGoal (by decide +kernel) (clearNorm 65633 65633 (by norm_num) (by decide) (by decide) [shape65633o0] (by decide +kernel))
private def curve65713a0 : Chart := ⟨65713,14333004,8850241,3658606978010,139072344741,13511833573953384,-936522116321,-35599430986,14993,-51856727665570670288,9260,-32027832867550484017,322990,29,8⟩
private def box65713a0 := curve65713a0.asBox
private theorem pass65713a0 : window curve65713a0 box65713a0 qs29 0 9=true := by decide +kernel
private theorem no65713a0 {u v:ℤ} : ¬ Parameters curve65713a0 u v := by
  apply misses (b:=box65713a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass65713a0
private def shape65713o0 : Shape 65713:=primeShape curve65713a0 (by
  constructor
  · change Nat.Prime 65713;norm_num
  · decide +kernel) no65713a0
theorem viaConic65713 : PowerfulEuclid.Cube.Primitive.SquareGoal 65713:=squareGoal (by decide +kernel) (clearNorm 65713 65713 (by norm_num) (by decide) (by decide) [shape65713o0] (by decide +kernel))
private def curve65729a0 : Chart := ⟨65729,11718655,12109592,250002787645211,21396691386499,772989786091167632,-123352831601703,-10557252158236,-113719,43372160821489904286746,-196428,74917180118042006342273,322931,25,11⟩
private def box65729a0 := curve65729a0.asBox
private theorem pass65729a0 : window curve65729a0 box65729a0 qs29 0 12=true := by decide +kernel
private theorem no65729a0 {u v:ℤ} : ¬ Parameters curve65729a0 u v := by
  apply misses (b:=box65729a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass65729a0
private def shape65729o0 : Shape 65729:=primeShape curve65729a0 (by
  constructor
  · change Nat.Prime 65729;norm_num
  · decide +kernel) no65729a0
theorem viaConic65729 : PowerfulEuclid.Cube.Primitive.SquareGoal 65729:=squareGoal (by decide +kernel) (clearNorm 65729 65729 (by norm_num) (by decide) (by decide) [shape65729o0] (by decide +kernel))
private def curve65761a0 : Chart := ⟨65761,16604416,2945745,555727067918687,28019952000,2264485102906161152,241737298034964,12188478623,-130397,-128445584930920792010928,250554,246804413343726681760363,322813,36,4⟩
private def box65761a0 := curve65761a0.asBox
private theorem pass65761a0 : window curve65761a0 box65761a0 qs29 0 5=true := by decide +kernel
private theorem no65761a0 {u v:ℤ} : ¬ Parameters curve65761a0 u v := by
  apply misses (b:=box65761a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass65761a0
private def shape65761o0 : Shape 65761:=primeShape curve65761a0 (by
  constructor
  · change Nat.Prime 65761;norm_num
  · decide +kernel) no65761a0
theorem viaConic65761 : PowerfulEuclid.Cube.Primitive.SquareGoal 65761:=squareGoal (by decide +kernel) (clearNorm 65761 65761 (by norm_num) (by decide) (by decide) [shape65761o0] (by decide +kernel))
private def curve65777a0 : Chart := ⟨65777,13616993,9958372,115599564783862318053,13300932156616057,426540482691725741036384,45092183109496365476,5188324622627361,68094399,11329655646363767811486562847236,82879312,13789593255203623692218093091969,322754,35,6⟩
private def box65777a0 := curve65777a0.asBox
private theorem pass65777a0 : window curve65777a0 box65777a0 qs29 0 7=true := by decide +kernel
private theorem no65777a0 {u v:ℤ} : ¬ Parameters curve65777a0 u v := by
  apply misses (b:=box65777a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass65777a0
private def shape65777o0 : Shape 65777:=primeShape curve65777a0 (by
  constructor
  · change Nat.Prime 65777;norm_num
  · decide +kernel) no65777a0
theorem viaConic65777 : PowerfulEuclid.Cube.Primitive.SquareGoal 65777:=squareGoal (by decide +kernel) (clearNorm 65777 65777 (by norm_num) (by decide) (by decide) [shape65777o0] (by decide +kernel))
private def ws : Array ℕ:=#[23,3,11,5,3,13,0,3,5,31,3,0,43,3,0,0,3,7,5,3,0,0,3,5,7,3,0,0,3,0,0,3]
private def accepted : List ℕ:=[65393,65473,65521,65537,65617,65633,65713,65729,65761,65777]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(4081+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange4081 {b : ℕ} (lo : 65297≤b) (hi : b<65809) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-4081,by omega⟩
  have eq : 16*(4081+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact viaConic65393
  · exact viaConic65473
  · exact viaConic65521
  · exact viaConic65537
  · exact viaConic65617
  · exact viaConic65633
  · exact viaConic65713
  · exact viaConic65729
  · exact viaConic65761
  · exact viaConic65777
#print axioms conicRange4081
end PrimeQuartic191889.AllSmall
