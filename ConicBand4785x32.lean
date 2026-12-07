import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve76561a0 : Chart := ⟨76561,19486215,8310016,37387113377099188783,202872357399897585,164653868389551592625400,6814364057016033376,36976540191379567,-72190751,-2166491030410645398950088419155,60066505,1802634582796017510737109256276,288020,14,12⟩
private def box76561a0 := curve76561a0.asBox
private theorem pass76561a0 : window curve76561a0 box76561a0 qs29 0 13=true := by decide +kernel
private theorem no76561a0 {u v:ℤ} : ¬ Parameters curve76561a0 u v := by
  apply misses (b:=box76561a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass76561a0
private def shape76561o0 : Shape 76561:=primeShape curve76561a0 (by
  constructor
  · change Nat.Prime 76561;norm_num
  · decide +kernel) no76561a0
theorem viaConic76561 : PowerfulEuclid.Cube.Primitive.SquareGoal 76561:=squareGoal (by decide +kernel) (clearNorm 76561 76561 (by norm_num) (by decide) (by decide) [shape76561o0] (by decide +kernel))
private def shape76577o0 : Shape 76577:=badShape 76577 73 624913 21181592 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def shape76577o1 : Shape 76577:=badShape 76577 73 12162472 17352943 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic76577 : PowerfulEuclid.Cube.Primitive.SquareGoal 76577:=squareGoal (by decide +kernel) (clearNorm 76577 73 (by norm_num) (by decide) (by decide) [shape76577o0,shape76577o1] (by decide +kernel))
private def curve76673a0 : Chart := ⟨76673,19209476,9040871,11850088761501161500,537435445182778571,50761976154405116551522,-3613078900951490331,-163863470282342678,-26814965,415022457256578879852811477588,30606458,-473704418673687499122304305477,287704,16,11⟩
private def box76673a0 := curve76673a0.asBox
private theorem pass76673a0 : window curve76673a0 box76673a0 qs29 0 12=true := by decide +kernel
private theorem no76673a0 {u v:ℤ} : ¬ Parameters curve76673a0 u v := by
  apply misses (b:=box76673a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass76673a0
private def shape76673o0 : Shape 76673:=primeShape curve76673a0 (by
  constructor
  · change Nat.Prime 76673;norm_num
  · decide +kernel) no76673a0
theorem viaConic76673 : PowerfulEuclid.Cube.Primitive.SquareGoal 76673:=squareGoal (by decide +kernel) (clearNorm 76673 76673 (by norm_num) (by decide) (by decide) [shape76673o0] (by decide +kernel))
private def curve76721a0 : Chart := ⟨76721,401281,21246820,85982113152781191945670131050183902055056889,248138312516116125427706605400024779076640,45387156047708359852467747186957054084481548601,-11103036015272880458957652339839346121884594,-32042578620276188729297876976543965885431,20184264279855423413,-118298579245427859584466118776897567380488863004440798564576225963,52625242422535631839,-308432912129744250903734736861524863729278834017729239483174463966,287569,55,19⟩
private def box76721a0 := curve76721a0.asBox
private theorem pass76721a0 : window curve76721a0 box76721a0 qs29 0 20=true := by decide +kernel
private theorem no76721a0 {u v:ℤ} : ¬ Parameters curve76721a0 u v := by
  apply misses (b:=box76721a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤19 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass76721a0
private def curve76721a1 : Chart := ⟨76721,401281,21246820,10596177795411766549176151808492021701912586778270805945,30579821552649909001341400995284319571579392769988688,5593377011667954679620258493241470563295896061196641956281,320394757020122879072279882120604787785907946149100088,924636664771936275633045519150842724410421325161481,-4968071767050286256128061,-840229872535248813645551498948983192839527149871941610941189559967676926868355179,27565306984986259321840897,4662008815573451333330408426377492654493510469872478739852018008297859195969116124,287569,70,15⟩
private def box76721a1 := curve76721a1.asBox
private theorem pass76721a1 : window curve76721a1 box76721a1 qs29 0 16=true := by decide +kernel
private theorem no76721a1 {u v:ℤ} : ¬ Parameters curve76721a1 u v := by
  apply misses (b:=box76721a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤15 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass76721a1
private def shape76721o0 : Shape 76721:=doubleShape curve76721a0 curve76721a1 17 4513 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no76721a0 no76721a1
private def curve76721a2 : Chart := ⟨76721,21179135,1741444,186891311498682226569327751323797915559763464,29549322109657349018915679813973380739949855,837869552129122012047655099505475472201376197985,-48848573460006576848485624617654678506200271,-7723431443612996761188341630343965520102786,7276280156101322269,-1593487256035881367758444947923822192293457091419656177817803042097,-1252109532675069826565,274208873308118854533796545955758082197764333454510692661736918728174,287569,332,0⟩
private def box76721a2 := curve76721a2.asBox
private theorem pass76721a2 : window curve76721a2 box76721a2 qs29 0 1=true := by decide +kernel
private theorem no76721a2 {u v:ℤ} : ¬ Parameters curve76721a2 u v := by
  apply misses (b:=box76721a2) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤0 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass76721a2
private def curve76721a3 : Chart := ⟨76721,21179135,1741444,2573315010129699186798705518253977567482883536675605729154788,406865966410147830432915040225951272988803932627180727796931,11536664159504567649810377030095280244027080073242828154504077179,362540098603108296043166729072217684701862821639250854657809,57321092442992217763089740915801748102379655469395645824485,12194308214908637889966710033,19819856840142418202402918877662726335194005580129697392602634247686493884406762503308394449,23263018418183295219818015808,37810237907082756520098735966191236694731353407714765382735297934647572755352309842074652721,287569,21,7⟩
private def box76721a3 := curve76721a3.asBox
private theorem pass76721a3 : window curve76721a3 box76721a3 qs29 0 8=true := by decide +kernel
private theorem no76721a3 {u v:ℤ} : ¬ Parameters curve76721a3 u v := by
  apply misses (b:=box76721a3) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass76721a3
private def shape76721o1 : Shape 76721:=doubleShape curve76721a2 curve76721a3 17 4513 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no76721a2 no76721a3
theorem viaConic76721 : PowerfulEuclid.Cube.Primitive.SquareGoal 76721:=squareGoal (by decide +kernel) (clearNorm 76721 17 (by norm_num) (by decide) (by decide) [shape76721o0,shape76721o1] (by decide +kernel))
private def curve76753a0 : Chart := ⟨76753,17623449,11898224,3705242119795211,44485334946000,15426986917362546423,-910201228490950,-10927924602109,397067,-1504754777536238719337546,-316115,1197973028483525709170967,287479,29,6⟩
private def box76753a0 := curve76753a0.asBox
private theorem pass76753a0 : window curve76753a0 box76753a0 qs29 0 7=true := by decide +kernel
private theorem no76753a0 {u v:ℤ} : ¬ Parameters curve76753a0 u v := by
  apply misses (b:=box76753a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass76753a0
private def shape76753o0 : Shape 76753:=primeShape curve76753a0 (by
  constructor
  · change Nat.Prime 76753;norm_num
  · decide +kernel) no76753a0
theorem viaConic76753 : PowerfulEuclid.Cube.Primitive.SquareGoal 76753:=squareGoal (by decide +kernel) (clearNorm 76753 76753 (by norm_num) (by decide) (by decide) [shape76753o0] (by decide +kernel))
private def curve76801a0 : Chart := ⟨76801,20507076,5697575,240798169178380,8433820690047,1079109289640965254,-66380134607543,-2324926948454,-58473,17394251917517526635096,445655,-132571192487152588931023,287344,31,5⟩
private def box76801a0 := curve76801a0.asBox
private theorem pass76801a0 : window curve76801a0 box76801a0 qs29 0 6=true := by decide +kernel
private theorem no76801a0 {u v:ℤ} : ¬ Parameters curve76801a0 u v := by
  apply misses (b:=box76801a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass76801a0
private def shape76801o0 : Shape 76801:=primeShape curve76801a0 (by
  constructor
  · change Nat.Prime 76801;norm_num
  · decide +kernel) no76801a0
theorem viaConic76801 : PowerfulEuclid.Cube.Primitive.SquareGoal 76801:=squareGoal (by decide +kernel) (clearNorm 76801 76801 (by norm_num) (by decide) (by decide) [shape76801o0] (by decide +kernel))
private def curve76913a0 : Chart := ⟨76913,17579144,12081431,166755002985426951,52530873039221500,478180198835805097588,-63359001976545937,-19959243375819949,-89412,16244892916749535025337743,24160547,-4389628895730933523551858035,287030,88,3⟩
private def box76913a0 := curve76913a0.asBox
private theorem pass76913a0 : window curve76913a0 box76913a0 qs29 0 4=true := by decide +kernel
private theorem no76913a0 {u v:ℤ} : ¬ Parameters curve76913a0 u v := by
  apply misses (b:=box76913a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass76913a0
private def shape76913o0 : Shape 76913:=primeShape curve76913a0 (by
  constructor
  · change Nat.Prime 76913;norm_num
  · decide +kernel) no76913a0
theorem viaConic76913 : PowerfulEuclid.Cube.Primitive.SquareGoal 76913:=squareGoal (by decide +kernel) (clearNorm 76913 76913 (by norm_num) (by decide) (by decide) [shape76913o0] (by decide +kernel))
private def curve76961a0 : Chart := ⟨76961,19711991,8202260,247349740,19711991,1057531637773,-3053551,-243346,-13,169718990894,332,-4334361921293,286896,20,8⟩
private def box76961a0 := curve76961a0.asBox
private theorem pass76961a0 : window curve76961a0 box76961a0 qs29 0 9=true := by decide +kernel
private theorem no76961a0 {u v:ℤ} : ¬ Parameters curve76961a0 u v := by
  apply misses (b:=box76961a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass76961a0
private def shape76961o0 : Shape 76961:=primeShape curve76961a0 (by
  constructor
  · change Nat.Prime 76961;norm_num
  · decide +kernel) no76961a0
theorem viaConic76961 : PowerfulEuclid.Cube.Primitive.SquareGoal 76961:=squareGoal (by decide +kernel) (clearNorm 76961 76961 (by norm_num) (by decide) (by decide) [shape76961o0] (by decide +kernel))
private def curve77041a0 : Chart := ⟨77041,16975711,13003380,3685922153140,59319,15186585509772673,-872531884799,-14042,-13150,47273857339574109489,32441,-116624426308222333531,286673,19,9⟩
private def box77041a0 := curve77041a0.asBox
private theorem pass77041a0 : window curve77041a0 box77041a0 qs29 0 10=true := by decide +kernel
private theorem no77041a0 {u v:ℤ} : ¬ Parameters curve77041a0 u v := by
  apply misses (b:=box77041a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass77041a0
private def shape77041o0 : Shape 77041:=primeShape curve77041a0 (by
  constructor
  · change Nat.Prime 77041;norm_num
  · decide +kernel) no77041a0
theorem viaConic77041 : PowerfulEuclid.Cube.Primitive.SquareGoal 77041:=squareGoal (by decide +kernel) (clearNorm 77041 77041 (by norm_num) (by decide) (by decide) [shape77041o0] (by decide +kernel))
private def ws : Array ℕ:=#[0,0,3,13,5,3,7,0,3,5,0,3,0,7,3,0,13,3,31,5,3,131,0,3,5,0,3,7,53,3,0,251]
private def accepted : List ℕ:=[76561,76577,76673,76721,76753,76801,76913,76961,77041]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(4785+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange4785 {b : ℕ} (lo : 76561≤b) (hi : b<77073) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-4785,by omega⟩
  have eq : 16*(4785+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact viaConic76561
  · exact viaConic76577
  · exact viaConic76673
  · exact viaConic76721
  · exact viaConic76753
  · exact viaConic76801
  · exact viaConic76913
  · exact viaConic76961
  · exact viaConic77041
#print axioms conicRange4785
end PrimeQuartic191889.AllSmall
