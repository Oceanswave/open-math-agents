import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve149297a0 : Chart := ⟨149297,44222488,37042423,990442783,11252458,6523033860466,427434275,4856097,184,517973341430837,-309,-869857404902873,174538,13,5⟩
private def box149297a0 := curve149297a0.asBox
private theorem pass149297a0 : window curve149297a0 box149297a0 qs29 0 6=true := by decide +kernel
private theorem no149297a0 {u v:ℤ} : ¬ Parameters curve149297a0 u v := by
  apply misses (b:=box149297a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass149297a0
private def shape149297o0 : Shape 149297:=primeShape curve149297a0 (by
  constructor
  · change Nat.Prime 149297;norm_num
  · decide +kernel) no149297a0
theorem viaConic149297 : PowerfulEuclid.Cube.Primitive.SquareGoal 149297:=squareGoal (by decide +kernel) (clearNorm 149297 149297 (by norm_num) (by decide) (by decide) [shape149297o0] (by decide +kernel))
private def curve149377a0 : Chart := ⟨149377,57721537,1160208,119457852313,11895775232,901238635652103,43584150014,4340168873,1329,436997206372349207,6025,1981119765533035344,174467,12,4⟩
private def box149377a0 := curve149377a0.asBox
private theorem pass149377a0 : window curve149377a0 box149377a0 qs29 0 5=true := by decide +kernel
private theorem no149377a0 {u v:ℤ} : ¬ Parameters curve149377a0 u v := by
  apply misses (b:=box149377a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass149377a0
private def shape149377o0 : Shape 149377:=primeShape curve149377a0 (by
  constructor
  · change Nat.Prime 149377;norm_num
  · decide +kernel) no149377a0
theorem viaConic149377 : PowerfulEuclid.Cube.Primitive.SquareGoal 149377:=squareGoal (by decide +kernel) (clearNorm 149377 149377 (by norm_num) (by decide) (by decide) [shape149377o0] (by decide +kernel))
private def curve149393a0 : Chart := ⟨149393,53074991,22742876,7579846959089671047694572,3440796552056186109255875,35138510164734522977761715437,2677773034228168464105805,1215548582061063505696158,7071693394,87784955522191324918515344974855653543,30285764487,375954434153293915931990730706167442760,174453,14,8⟩
private def box149393a0 := curve149393a0.asBox
private theorem pass149393a0 : window curve149393a0 box149393a0 qs29 0 9=true := by decide +kernel
private theorem no149393a0 {u v:ℤ} : ¬ Parameters curve149393a0 u v := by
  apply misses (b:=box149393a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass149393a0
private def shape149393o0 : Shape 149393:=primeShape curve149393a0 (by
  constructor
  · change Nat.Prime 149393;norm_num
  · decide +kernel) no149393a0
theorem viaConic149393 : PowerfulEuclid.Cube.Primitive.SquareGoal 149393:=squareGoal (by decide +kernel) (clearNorm 149393 149393 (by norm_num) (by decide) (by decide) [shape149393o0] (by decide +kernel))
private def curve149441a0 : Chart := ⟨149441,30399289,49125260,16429016705083,1534803555375,75207206793227464,-4914688409066,-459131631503,27547,-619752355151444334496,77,-1732345857866962419,174411,13,8⟩
private def box149441a0 := curve149441a0.asBox
private theorem pass149441a0 : window curve149441a0 box149441a0 qs29 0 9=true := by decide +kernel
private theorem no149441a0 {u v:ℤ} : ¬ Parameters curve149441a0 u v := by
  apply misses (b:=box149441a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass149441a0
private def shape149441o0 : Shape 149441:=primeShape curve149441a0 (by
  constructor
  · change Nat.Prime 149441;norm_num
  · decide +kernel) no149441a0
theorem viaConic149441 : PowerfulEuclid.Cube.Primitive.SquareGoal 149441:=squareGoal (by decide +kernel) (clearNorm 149441 149441 (by norm_num) (by decide) (by decide) [shape149441o0] (by decide +kernel))
private def curve149489a0 : Chart := ⟨149489,56444087,12437440,2673699255752613240026533123,974871715723574699641642717,16882543151253948452108295589720,36726425249475886179898552,13391017377259924903031795,-63448281430,-14713765663333118417169643722767947391297,-964069143163,-223569293541868117373869636289420243737687,174369,16,4⟩
private def box149489a0 := curve149489a0.asBox
private theorem pass149489a0 : window curve149489a0 box149489a0 qs29 0 5=true := by decide +kernel
private theorem no149489a0 {u v:ℤ} : ¬ Parameters curve149489a0 u v := by
  apply misses (b:=box149489a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass149489a0
private def shape149489o0 : Shape 149489:=primeShape curve149489a0 (by
  constructor
  · change Nat.Prime 149489;norm_num
  · decide +kernel) no149489a0
theorem viaConic149489 : PowerfulEuclid.Cube.Primitive.SquareGoal 149489:=squareGoal (by decide +kernel) (clearNorm 149489 149489 (by norm_num) (by decide) (by decide) [shape149489o0] (by decide +kernel))
private def curve149521a0 : Chart := ⟨149521,55569745,15961644,24331915237680344333,217098989381171601,180909857934676779380516,10253225571947955252,91483341439557641,15824779,1206379929691667827504107790947,32158090,2451527086300435933227350202551,174341,26,2⟩
private def box149521a0 := curve149521a0.asBox
private theorem pass149521a0 : window curve149521a0 box149521a0 qs29 0 3=true := by decide +kernel
private theorem no149521a0 {u v:ℤ} : ¬ Parameters curve149521a0 u v := by
  apply misses (b:=box149521a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤2 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass149521a0
private def shape149521o0 : Shape 149521:=primeShape curve149521a0 (by
  constructor
  · change Nat.Prime 149521;norm_num
  · decide +kernel) no149521a0
theorem viaConic149521 : PowerfulEuclid.Cube.Primitive.SquareGoal 149521:=squareGoal (by decide +kernel) (clearNorm 149521 149521 (by norm_num) (by decide) (by decide) [shape149521o0] (by decide +kernel))
private def curve149713a0 : Chart := ⟨149713,50374504,28601991,16917986269,38075750,119921561938962,7992098791,17987079,593,33594187764677126,-1756,-99479584679212535,174174,15,4⟩
private def box149713a0 := curve149713a0.asBox
private theorem pass149713a0 : window curve149713a0 box149713a0 qs29 0 5=true := by decide +kernel
private theorem no149713a0 {u v:ℤ} : ¬ Parameters curve149713a0 u v := by
  apply misses (b:=box149713a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass149713a0
private def shape149713o0 : Shape 149713:=primeShape curve149713a0 (by
  constructor
  · change Nat.Prime 149713;norm_num
  · decide +kernel) no149713a0
theorem viaConic149713 : PowerfulEuclid.Cube.Primitive.SquareGoal 149713:=squareGoal (by decide +kernel) (clearNorm 149713 149713 (by norm_num) (by decide) (by decide) [shape149713o0] (by decide +kernel))
private def curve149729a0 : Chart := ⟨149729,31234583,48796940,1458979202136887421952,33626385818787255167,7852596690702950179164755,707372368009446034305,16303437450921976918,-322007671,-1225966210177969301235077607657342,-129945728,-494736883721559634554927913079225,174160,10,8⟩
private def box149729a0 := curve149729a0.asBox
private theorem pass149729a0 : window curve149729a0 box149729a0 qs29 0 9=true := by decide +kernel
private theorem no149729a0 {u v:ℤ} : ¬ Parameters curve149729a0 u v := by
  apply misses (b:=box149729a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass149729a0
private def shape149729o0 : Shape 149729:=primeShape curve149729a0 (by
  constructor
  · change Nat.Prime 149729;norm_num
  · decide +kernel) no149729a0
theorem viaConic149729 : PowerfulEuclid.Cube.Primitive.SquareGoal 149729:=squareGoal (by decide +kernel) (clearNorm 149729 149729 (by norm_num) (by decide) (by decide) [shape149729o0] (by decide +kernel))
private def ws : Array ℕ:=#[3,11,0,3,59,5,3,0,0,3,5,0,3,19,0,3,0,229,3,7,5,3,13,11,3,5,7,3,0,0,3,31]
private def accepted : List ℕ:=[149297,149377,149393,149441,149489,149521,149713,149729]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(9329+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange9329 {b : ℕ} (lo : 149265≤b) (hi : b<149777) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-9329,by omega⟩
  have eq : 16*(9329+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic149297
  · exact viaConic149377
  · exact viaConic149393
  · exact viaConic149441
  · exact viaConic149489
  · exact viaConic149521
  · exact viaConic149713
  · exact viaConic149729
#print axioms conicRange9329
end PrimeQuartic191889.AllSmall
