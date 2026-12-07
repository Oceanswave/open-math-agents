import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def shape93521o0 : Shape 93521:=badShape 93521 41 2642380 28477519 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def curve93521a0 : Chart := ⟨93521,15467569,24056300,211770751698444046367746378479477690097,28721489291218908751433136107905229325,623115958179650831002325194545152896809064,-57892176533402852115471436728136426550,-7851648610650426406740492849046194317,88704072708783017,-15110065036096873186862788360407732333264239964725062460975,108209650766091242,-18432692103967779325470819845187868673586704829382556460703,247882,18,12⟩
private def box93521a0 := curve93521a0.asBox
private theorem pass93521a0 : window curve93521a0 box93521a0 qs29 0 13=true := by decide +kernel
private theorem no93521a0 {u v:ℤ} : ¬ Parameters curve93521a0 u v := by
  apply misses (b:=box93521a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass93521a0
private def curve93521a1 : Chart := ⟨93521,15467569,24056300,964088282443841066605839517231247839900359723741514817237,130754842479003584458227758626569013943063202307550900175,2836741094163440091926794963215898037838100128902233617355244,-286588702143172092281823733478896986698973260138172509575,-38868702469864702219376539893314712574039295260189218952,-60086332374853980962696665,50668454451828580604412114133286504882150407266150596035955213840637868772325971517996,546366833469582993159718244,-460729785318514416377599217429679010825262241036077904506430106160011125229474829218585,247882,27,8⟩
private def box93521a1 := curve93521a1.asBox
private theorem pass93521a1 : window curve93521a1 box93521a1 qs29 0 9=true := by decide +kernel
private theorem no93521a1 {u v:ℤ} : ¬ Parameters curve93521a1 u v := by
  apply misses (b:=box93521a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass93521a1
private def shape93521o1 : Shape 93521:=doubleShape curve93521a0 curve93521a1 41 2281 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no93521a0 no93521a1
theorem viaConic93521 : PowerfulEuclid.Cube.Primitive.SquareGoal 93521:=squareGoal (by decide +kernel) (clearNorm 93521 41 (by norm_num) (by decide) (by decide) [shape93521o0,shape93521o1] (by decide +kernel))
private def curve93553a0 : Chart := ⟨93553,14721696,24536969,221251527,3286064,827539701552,59331892,881207,124,27517719814771,17,3772590619767,247819,18,9⟩
private def box93553a0 := curve93553a0.asBox
private theorem pass93553a0 : window curve93553a0 box93553a0 qs29 0 10=true := by decide +kernel
private theorem no93553a0 {u v:ℤ} : ¬ Parameters curve93553a0 u v := by
  apply misses (b:=box93553a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass93553a0
private def shape93553o0 : Shape 93553:=primeShape curve93553a0 (by
  constructor
  · change Nat.Prime 93553;norm_num
  · decide +kernel) no93553a0
theorem viaConic93553 : PowerfulEuclid.Cube.Primitive.SquareGoal 93553:=squareGoal (by decide +kernel) (clearNorm 93553 93553 (by norm_num) (by decide) (by decide) [shape93553o0] (by decide +kernel))
private def curve93601a0 : Chart := ⟨93601,27845585,6683976,161265544302815713319,521404673147545,850980136298373420457860,41153220772493015581,133056826978234,-130414559,-28320945174707456009390531033434,-9398490,-2040984703364570501899997315579,247723,13,8⟩
private def box93601a0 := curve93601a0.asBox
private theorem pass93601a0 : window curve93601a0 box93601a0 qs29 0 9=true := by decide +kernel
private theorem no93601a0 {u v:ℤ} : ¬ Parameters curve93601a0 u v := by
  apply misses (b:=box93601a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass93601a0
private def shape93601o0 : Shape 93601:=primeShape curve93601a0 (by
  constructor
  · change Nat.Prime 93601;norm_num
  · decide +kernel) no93601a0
theorem viaConic93601 : PowerfulEuclid.Cube.Primitive.SquareGoal 93601:=squareGoal (by decide +kernel) (clearNorm 93601 93601 (by norm_num) (by decide) (by decide) [shape93601o0] (by decide +kernel))
private def curve93761a0 : Chart := ⟨93761,10525916,26710855,36286960095610487451,6491471943773445244,28854543448430979834790,1196146704718637213,213981902971733623,-12578161,-11963691826457684210757373388,37231430,35412597658618888536640482999,247406,40,18⟩
private def box93761a0 := curve93761a0.asBox
private theorem pass93761a0 : window curve93761a0 box93761a0 qs29 0 19=true := by decide +kernel
private theorem no93761a0 {u v:ℤ} : ¬ Parameters curve93761a0 u v := by
  apply misses (b:=box93761a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤18 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass93761a0
private def shape93761o0 : Shape 93761:=primeShape curve93761a0 (by
  constructor
  · change Nat.Prime 93761;norm_num
  · decide +kernel) no93761a0
theorem viaConic93761 : PowerfulEuclid.Cube.Primitive.SquareGoal 93761:=squareGoal (by decide +kernel) (clearNorm 93761 93761 (by norm_num) (by decide) (by decide) [shape93761o0] (by decide +kernel))
private def curve93809a0 : Chart := ⟨93809,7792148,27655265,146802268,17303,409618542710,4912357,579,-64,-877236590099,-101,-1384388993750,247311,15,13⟩
private def box93809a0 := curve93809a0.asBox
private theorem pass93809a0 : window curve93809a0 box93809a0 qs29 0 14=true := by decide +kernel
private theorem no93809a0 {u v:ℤ} : ¬ Parameters curve93809a0 u v := by
  apply misses (b:=box93809a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤13 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass93809a0
private def shape93809o0 : Shape 93809:=primeShape curve93809a0 (by
  constructor
  · change Nat.Prime 93809;norm_num
  · decide +kernel) no93809a0
theorem viaConic93809 : PowerfulEuclid.Cube.Primitive.SquareGoal 93809:=squareGoal (by decide +kernel) (clearNorm 93809 93809 (by norm_num) (by decide) (by decide) [shape93809o0] (by decide +kernel))
private def shape93857o0 : Shape 93857:=badShape 93857 17 18114208 22331023 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def shape93857o1 : Shape 93857:=badShape 93857 17 20271953 20392328 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic93857 : PowerfulEuclid.Cube.Primitive.SquareGoal 93857:=squareGoal (by decide +kernel) (clearNorm 93857 17 (by norm_num) (by decide) (by decide) [shape93857o0,shape93857o1] (by decide +kernel))
private def curve93889a0 : Chart := ⟨93889,22591088,17812575,2979278356309858140073,127174784395002248,14160058160409082997578800,-467375508134749578280,-19950596208191143,-571374238,1269230678956553948333718593554811,227068767,-504402589654799157425643655924622,247153,14,10⟩
private def box93889a0 := curve93889a0.asBox
private theorem pass93889a0 : window curve93889a0 box93889a0 qs29 0 11=true := by decide +kernel
private theorem no93889a0 {u v:ℤ} : ¬ Parameters curve93889a0 u v := by
  apply misses (b:=box93889a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass93889a0
private def shape93889o0 : Shape 93889:=primeShape curve93889a0 (by
  constructor
  · change Nat.Prime 93889;norm_num
  · decide +kernel) no93889a0
theorem viaConic93889 : PowerfulEuclid.Cube.Primitive.SquareGoal 93889:=squareGoal (by decide +kernel) (clearNorm 93889 93889 (by norm_num) (by decide) (by decide) [shape93889o0] (by decide +kernel))
private def curve93937a0 : Chart := ⟨93937,26707312,10753353,5618353850254983163721,1060205182257735018864,26170849644789851186552276,1683284475932750045158,317642315198232627353,-56367344,-441971050935069405921252276744853,-5834518451,-45747911263807697801286416150698941,247059,81,1⟩
private def box93937a0 := curve93937a0.asBox
private theorem pass93937a0 : window curve93937a0 box93937a0 qs29 0 2=true := by decide +kernel
private theorem no93937a0 {u v:ℤ} : ¬ Parameters curve93937a0 u v := by
  apply misses (b:=box93937a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤1 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass93937a0
private def shape93937o0 : Shape 93937:=primeShape curve93937a0 (by
  constructor
  · change Nat.Prime 93937;norm_num
  · decide +kernel) no93937a0
theorem viaConic93937 : PowerfulEuclid.Cube.Primitive.SquareGoal 93937:=squareGoal (by decide +kernel) (clearNorm 93937 93937 (by norm_num) (by decide) (by decide) [shape93937o0] (by decide +kernel))
private def ws : Array ℕ:=#[7,211,3,5,0,3,0,7,3,0,179,3,71,5,3,43,31,3,5,0,3,7,0,3,11,0,3,0,5,3,0,47]
private def accepted : List ℕ:=[93521,93553,93601,93761,93809,93857,93889,93937]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(5841+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange5841 {b : ℕ} (lo : 93457≤b) (hi : b<93969) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-5841,by omega⟩
  have eq : 16*(5841+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact viaConic93521
  · exact viaConic93553
  · exact viaConic93601
  · exact viaConic93761
  · exact viaConic93809
  · exact viaConic93857
  · exact viaConic93889
  · exact viaConic93937
#print axioms conicRange5841
end PrimeQuartic191889.AllSmall
