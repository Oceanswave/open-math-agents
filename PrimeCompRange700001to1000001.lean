import PrimeComp87500x384
import PrimeComp87884x384
import PrimeComp88268x384
import PrimeComp88652x384
import PrimeComp89036x384
import PrimeComp89420x384
import PrimeComp89804x384
import PrimeComp90188x384
import PrimeComp90572x384
import PrimeComp90956x384
import PrimeComp91340x384
import PrimeComp91724x384
import PrimeComp92108x384
import PrimeComp92492x384
import PrimeComp92876x384
import PrimeComp93260x384
import PrimeComp93644x384
import PrimeComp94028x384
import PrimeComp94412x384
import PrimeComp94796x384
import PrimeComp95180x384
import PrimeComp95564x384
import PrimeComp95948x384
import PrimeComp96332x384
import PrimeComp96716x384
import PrimeComp97100x384
import PrimeComp97484x384
import PrimeComp97868x384
import PrimeComp98252x384
import PrimeComp98636x384
import PrimeComp99020x384
import PrimeComp99404x384
import PrimeComp99788x384
import PrimeComp100172x384
import PrimeComp100556x384
import PrimeComp100940x384
import PrimeComp101324x384
import PrimeComp101708x384
import PrimeComp102092x384
import PrimeComp102476x384
import PrimeComp102860x384
import PrimeComp103244x384
import PrimeComp103628x384
import PrimeComp104012x384
import PrimeComp104396x384
import PrimeComp104780x384
import PrimeComp105164x384
import PrimeComp105548x384
import PrimeComp105932x384
import PrimeComp106316x384
import PrimeComp106700x384
import PrimeComp107084x384
import PrimeComp107468x384
import PrimeComp107852x384
import PrimeComp108236x384
import PrimeComp108620x384
import PrimeComp109004x384
import PrimeComp109388x384
import PrimeComp109772x384
import PrimeComp110156x384
import PrimeComp110540x384
import PrimeComp110924x384
import PrimeComp111308x384
import PrimeComp111692x384
import PrimeComp112076x384
import PrimeComp112460x384
import PrimeComp112844x384
import PrimeComp113228x384
import PrimeComp113612x384
import PrimeComp113996x384
import PrimeComp114380x384
import PrimeComp114764x384
import PrimeComp115148x384
import PrimeComp115532x384
import PrimeComp115916x384
import PrimeComp116300x384
import PrimeComp116684x384
import PrimeComp117068x384
import PrimeComp117452x384
import PrimeComp117836x384
import PrimeComp118220x384
import PrimeComp118604x384
import PrimeComp118988x384
import PrimeComp119372x384
import PrimeComp119756x384
import PrimeComp120140x384
import PrimeComp120524x384
import PrimeComp120908x384
import PrimeComp121292x384
import PrimeComp121676x384
import PrimeComp122060x384
import PrimeComp122444x384
import PrimeComp122828x384
import PrimeComp123212x384
import PrimeComp123596x384
import PrimeComp123980x384
import PrimeComp124364x384
import PrimeComp124748x252
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private theorem part87884to88652 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 703073≤d) (hi : d<709217) : ExcludesThrough 4096 d := by
  by_cases lt : d<706145
  · exact primeComp87884 pr mod lo lt
  · exact primeComp88268 pr mod (by omega) hi
private theorem part87500to88652 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 700001≤d) (hi : d<709217) : ExcludesThrough 4096 d := by
  by_cases lt : d<703073
  · exact primeComp87500 pr mod lo lt
  · exact part87884to88652 pr mod (by omega) hi
private theorem part89036to89804 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 712289≤d) (hi : d<718433) : ExcludesThrough 4096 d := by
  by_cases lt : d<715361
  · exact primeComp89036 pr mod lo lt
  · exact primeComp89420 pr mod (by omega) hi
private theorem part88652to89804 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 709217≤d) (hi : d<718433) : ExcludesThrough 4096 d := by
  by_cases lt : d<712289
  · exact primeComp88652 pr mod lo lt
  · exact part89036to89804 pr mod (by omega) hi
private theorem part87500to89804 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 700001≤d) (hi : d<718433) : ExcludesThrough 4096 d := by
  by_cases lt : d<709217
  · exact part87500to88652 pr mod lo lt
  · exact part88652to89804 pr mod (by omega) hi
private theorem part90188to90956 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 721505≤d) (hi : d<727649) : ExcludesThrough 4096 d := by
  by_cases lt : d<724577
  · exact primeComp90188 pr mod lo lt
  · exact primeComp90572 pr mod (by omega) hi
private theorem part89804to90956 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 718433≤d) (hi : d<727649) : ExcludesThrough 4096 d := by
  by_cases lt : d<721505
  · exact primeComp89804 pr mod lo lt
  · exact part90188to90956 pr mod (by omega) hi
private theorem part91340to92108 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 730721≤d) (hi : d<736865) : ExcludesThrough 4096 d := by
  by_cases lt : d<733793
  · exact primeComp91340 pr mod lo lt
  · exact primeComp91724 pr mod (by omega) hi
private theorem part90956to92108 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 727649≤d) (hi : d<736865) : ExcludesThrough 4096 d := by
  by_cases lt : d<730721
  · exact primeComp90956 pr mod lo lt
  · exact part91340to92108 pr mod (by omega) hi
private theorem part89804to92108 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 718433≤d) (hi : d<736865) : ExcludesThrough 4096 d := by
  by_cases lt : d<727649
  · exact part89804to90956 pr mod lo lt
  · exact part90956to92108 pr mod (by omega) hi
private theorem part87500to92108 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 700001≤d) (hi : d<736865) : ExcludesThrough 4096 d := by
  by_cases lt : d<718433
  · exact part87500to89804 pr mod lo lt
  · exact part89804to92108 pr mod (by omega) hi
private theorem part92492to93260 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 739937≤d) (hi : d<746081) : ExcludesThrough 4096 d := by
  by_cases lt : d<743009
  · exact primeComp92492 pr mod lo lt
  · exact primeComp92876 pr mod (by omega) hi
private theorem part92108to93260 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 736865≤d) (hi : d<746081) : ExcludesThrough 4096 d := by
  by_cases lt : d<739937
  · exact primeComp92108 pr mod lo lt
  · exact part92492to93260 pr mod (by omega) hi
private theorem part93644to94412 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 749153≤d) (hi : d<755297) : ExcludesThrough 4096 d := by
  by_cases lt : d<752225
  · exact primeComp93644 pr mod lo lt
  · exact primeComp94028 pr mod (by omega) hi
private theorem part93260to94412 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 746081≤d) (hi : d<755297) : ExcludesThrough 4096 d := by
  by_cases lt : d<749153
  · exact primeComp93260 pr mod lo lt
  · exact part93644to94412 pr mod (by omega) hi
private theorem part92108to94412 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 736865≤d) (hi : d<755297) : ExcludesThrough 4096 d := by
  by_cases lt : d<746081
  · exact part92108to93260 pr mod lo lt
  · exact part93260to94412 pr mod (by omega) hi
private theorem part94796to95564 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 758369≤d) (hi : d<764513) : ExcludesThrough 4096 d := by
  by_cases lt : d<761441
  · exact primeComp94796 pr mod lo lt
  · exact primeComp95180 pr mod (by omega) hi
private theorem part94412to95564 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 755297≤d) (hi : d<764513) : ExcludesThrough 4096 d := by
  by_cases lt : d<758369
  · exact primeComp94412 pr mod lo lt
  · exact part94796to95564 pr mod (by omega) hi
private theorem part95948to96716 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 767585≤d) (hi : d<773729) : ExcludesThrough 4096 d := by
  by_cases lt : d<770657
  · exact primeComp95948 pr mod lo lt
  · exact primeComp96332 pr mod (by omega) hi
private theorem part95564to96716 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 764513≤d) (hi : d<773729) : ExcludesThrough 4096 d := by
  by_cases lt : d<767585
  · exact primeComp95564 pr mod lo lt
  · exact part95948to96716 pr mod (by omega) hi
private theorem part94412to96716 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 755297≤d) (hi : d<773729) : ExcludesThrough 4096 d := by
  by_cases lt : d<764513
  · exact part94412to95564 pr mod lo lt
  · exact part95564to96716 pr mod (by omega) hi
private theorem part92108to96716 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 736865≤d) (hi : d<773729) : ExcludesThrough 4096 d := by
  by_cases lt : d<755297
  · exact part92108to94412 pr mod lo lt
  · exact part94412to96716 pr mod (by omega) hi
private theorem part87500to96716 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 700001≤d) (hi : d<773729) : ExcludesThrough 4096 d := by
  by_cases lt : d<736865
  · exact part87500to92108 pr mod lo lt
  · exact part92108to96716 pr mod (by omega) hi
private theorem part97100to97868 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 776801≤d) (hi : d<782945) : ExcludesThrough 4096 d := by
  by_cases lt : d<779873
  · exact primeComp97100 pr mod lo lt
  · exact primeComp97484 pr mod (by omega) hi
private theorem part96716to97868 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 773729≤d) (hi : d<782945) : ExcludesThrough 4096 d := by
  by_cases lt : d<776801
  · exact primeComp96716 pr mod lo lt
  · exact part97100to97868 pr mod (by omega) hi
private theorem part98252to99020 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 786017≤d) (hi : d<792161) : ExcludesThrough 4096 d := by
  by_cases lt : d<789089
  · exact primeComp98252 pr mod lo lt
  · exact primeComp98636 pr mod (by omega) hi
private theorem part97868to99020 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 782945≤d) (hi : d<792161) : ExcludesThrough 4096 d := by
  by_cases lt : d<786017
  · exact primeComp97868 pr mod lo lt
  · exact part98252to99020 pr mod (by omega) hi
private theorem part96716to99020 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 773729≤d) (hi : d<792161) : ExcludesThrough 4096 d := by
  by_cases lt : d<782945
  · exact part96716to97868 pr mod lo lt
  · exact part97868to99020 pr mod (by omega) hi
private theorem part99404to100172 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 795233≤d) (hi : d<801377) : ExcludesThrough 4096 d := by
  by_cases lt : d<798305
  · exact primeComp99404 pr mod lo lt
  · exact primeComp99788 pr mod (by omega) hi
private theorem part99020to100172 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 792161≤d) (hi : d<801377) : ExcludesThrough 4096 d := by
  by_cases lt : d<795233
  · exact primeComp99020 pr mod lo lt
  · exact part99404to100172 pr mod (by omega) hi
private theorem part100556to101324 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 804449≤d) (hi : d<810593) : ExcludesThrough 4096 d := by
  by_cases lt : d<807521
  · exact primeComp100556 pr mod lo lt
  · exact primeComp100940 pr mod (by omega) hi
private theorem part100172to101324 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 801377≤d) (hi : d<810593) : ExcludesThrough 4096 d := by
  by_cases lt : d<804449
  · exact primeComp100172 pr mod lo lt
  · exact part100556to101324 pr mod (by omega) hi
private theorem part99020to101324 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 792161≤d) (hi : d<810593) : ExcludesThrough 4096 d := by
  by_cases lt : d<801377
  · exact part99020to100172 pr mod lo lt
  · exact part100172to101324 pr mod (by omega) hi
private theorem part96716to101324 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 773729≤d) (hi : d<810593) : ExcludesThrough 4096 d := by
  by_cases lt : d<792161
  · exact part96716to99020 pr mod lo lt
  · exact part99020to101324 pr mod (by omega) hi
private theorem part101708to102476 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 813665≤d) (hi : d<819809) : ExcludesThrough 4096 d := by
  by_cases lt : d<816737
  · exact primeComp101708 pr mod lo lt
  · exact primeComp102092 pr mod (by omega) hi
private theorem part101324to102476 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 810593≤d) (hi : d<819809) : ExcludesThrough 4096 d := by
  by_cases lt : d<813665
  · exact primeComp101324 pr mod lo lt
  · exact part101708to102476 pr mod (by omega) hi
private theorem part102860to103628 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 822881≤d) (hi : d<829025) : ExcludesThrough 4096 d := by
  by_cases lt : d<825953
  · exact primeComp102860 pr mod lo lt
  · exact primeComp103244 pr mod (by omega) hi
private theorem part102476to103628 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 819809≤d) (hi : d<829025) : ExcludesThrough 4096 d := by
  by_cases lt : d<822881
  · exact primeComp102476 pr mod lo lt
  · exact part102860to103628 pr mod (by omega) hi
private theorem part101324to103628 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 810593≤d) (hi : d<829025) : ExcludesThrough 4096 d := by
  by_cases lt : d<819809
  · exact part101324to102476 pr mod lo lt
  · exact part102476to103628 pr mod (by omega) hi
private theorem part104012to104780 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 832097≤d) (hi : d<838241) : ExcludesThrough 4096 d := by
  by_cases lt : d<835169
  · exact primeComp104012 pr mod lo lt
  · exact primeComp104396 pr mod (by omega) hi
private theorem part103628to104780 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 829025≤d) (hi : d<838241) : ExcludesThrough 4096 d := by
  by_cases lt : d<832097
  · exact primeComp103628 pr mod lo lt
  · exact part104012to104780 pr mod (by omega) hi
private theorem part104780to105548 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 838241≤d) (hi : d<844385) : ExcludesThrough 4096 d := by
  by_cases lt : d<841313
  · exact primeComp104780 pr mod lo lt
  · exact primeComp105164 pr mod (by omega) hi
private theorem part105548to106316 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 844385≤d) (hi : d<850529) : ExcludesThrough 4096 d := by
  by_cases lt : d<847457
  · exact primeComp105548 pr mod lo lt
  · exact primeComp105932 pr mod (by omega) hi
private theorem part104780to106316 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 838241≤d) (hi : d<850529) : ExcludesThrough 4096 d := by
  by_cases lt : d<844385
  · exact part104780to105548 pr mod lo lt
  · exact part105548to106316 pr mod (by omega) hi
private theorem part103628to106316 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 829025≤d) (hi : d<850529) : ExcludesThrough 4096 d := by
  by_cases lt : d<838241
  · exact part103628to104780 pr mod lo lt
  · exact part104780to106316 pr mod (by omega) hi
private theorem part101324to106316 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 810593≤d) (hi : d<850529) : ExcludesThrough 4096 d := by
  by_cases lt : d<829025
  · exact part101324to103628 pr mod lo lt
  · exact part103628to106316 pr mod (by omega) hi
private theorem part96716to106316 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 773729≤d) (hi : d<850529) : ExcludesThrough 4096 d := by
  by_cases lt : d<810593
  · exact part96716to101324 pr mod lo lt
  · exact part101324to106316 pr mod (by omega) hi
private theorem part87500to106316 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 700001≤d) (hi : d<850529) : ExcludesThrough 4096 d := by
  by_cases lt : d<773729
  · exact part87500to96716 pr mod lo lt
  · exact part96716to106316 pr mod (by omega) hi
private theorem part106700to107468 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 853601≤d) (hi : d<859745) : ExcludesThrough 4096 d := by
  by_cases lt : d<856673
  · exact primeComp106700 pr mod lo lt
  · exact primeComp107084 pr mod (by omega) hi
private theorem part106316to107468 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 850529≤d) (hi : d<859745) : ExcludesThrough 4096 d := by
  by_cases lt : d<853601
  · exact primeComp106316 pr mod lo lt
  · exact part106700to107468 pr mod (by omega) hi
private theorem part107852to108620 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 862817≤d) (hi : d<868961) : ExcludesThrough 4096 d := by
  by_cases lt : d<865889
  · exact primeComp107852 pr mod lo lt
  · exact primeComp108236 pr mod (by omega) hi
private theorem part107468to108620 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 859745≤d) (hi : d<868961) : ExcludesThrough 4096 d := by
  by_cases lt : d<862817
  · exact primeComp107468 pr mod lo lt
  · exact part107852to108620 pr mod (by omega) hi
private theorem part106316to108620 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 850529≤d) (hi : d<868961) : ExcludesThrough 4096 d := by
  by_cases lt : d<859745
  · exact part106316to107468 pr mod lo lt
  · exact part107468to108620 pr mod (by omega) hi
private theorem part109004to109772 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 872033≤d) (hi : d<878177) : ExcludesThrough 4096 d := by
  by_cases lt : d<875105
  · exact primeComp109004 pr mod lo lt
  · exact primeComp109388 pr mod (by omega) hi
private theorem part108620to109772 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 868961≤d) (hi : d<878177) : ExcludesThrough 4096 d := by
  by_cases lt : d<872033
  · exact primeComp108620 pr mod lo lt
  · exact part109004to109772 pr mod (by omega) hi
private theorem part110156to110924 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 881249≤d) (hi : d<887393) : ExcludesThrough 4096 d := by
  by_cases lt : d<884321
  · exact primeComp110156 pr mod lo lt
  · exact primeComp110540 pr mod (by omega) hi
private theorem part109772to110924 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 878177≤d) (hi : d<887393) : ExcludesThrough 4096 d := by
  by_cases lt : d<881249
  · exact primeComp109772 pr mod lo lt
  · exact part110156to110924 pr mod (by omega) hi
private theorem part108620to110924 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 868961≤d) (hi : d<887393) : ExcludesThrough 4096 d := by
  by_cases lt : d<878177
  · exact part108620to109772 pr mod lo lt
  · exact part109772to110924 pr mod (by omega) hi
private theorem part106316to110924 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 850529≤d) (hi : d<887393) : ExcludesThrough 4096 d := by
  by_cases lt : d<868961
  · exact part106316to108620 pr mod lo lt
  · exact part108620to110924 pr mod (by omega) hi
private theorem part111308to112076 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 890465≤d) (hi : d<896609) : ExcludesThrough 4096 d := by
  by_cases lt : d<893537
  · exact primeComp111308 pr mod lo lt
  · exact primeComp111692 pr mod (by omega) hi
private theorem part110924to112076 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 887393≤d) (hi : d<896609) : ExcludesThrough 4096 d := by
  by_cases lt : d<890465
  · exact primeComp110924 pr mod lo lt
  · exact part111308to112076 pr mod (by omega) hi
private theorem part112460to113228 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 899681≤d) (hi : d<905825) : ExcludesThrough 4096 d := by
  by_cases lt : d<902753
  · exact primeComp112460 pr mod lo lt
  · exact primeComp112844 pr mod (by omega) hi
private theorem part112076to113228 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 896609≤d) (hi : d<905825) : ExcludesThrough 4096 d := by
  by_cases lt : d<899681
  · exact primeComp112076 pr mod lo lt
  · exact part112460to113228 pr mod (by omega) hi
private theorem part110924to113228 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 887393≤d) (hi : d<905825) : ExcludesThrough 4096 d := by
  by_cases lt : d<896609
  · exact part110924to112076 pr mod lo lt
  · exact part112076to113228 pr mod (by omega) hi
private theorem part113612to114380 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 908897≤d) (hi : d<915041) : ExcludesThrough 4096 d := by
  by_cases lt : d<911969
  · exact primeComp113612 pr mod lo lt
  · exact primeComp113996 pr mod (by omega) hi
private theorem part113228to114380 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 905825≤d) (hi : d<915041) : ExcludesThrough 4096 d := by
  by_cases lt : d<908897
  · exact primeComp113228 pr mod lo lt
  · exact part113612to114380 pr mod (by omega) hi
private theorem part114764to115532 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 918113≤d) (hi : d<924257) : ExcludesThrough 4096 d := by
  by_cases lt : d<921185
  · exact primeComp114764 pr mod lo lt
  · exact primeComp115148 pr mod (by omega) hi
private theorem part114380to115532 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 915041≤d) (hi : d<924257) : ExcludesThrough 4096 d := by
  by_cases lt : d<918113
  · exact primeComp114380 pr mod lo lt
  · exact part114764to115532 pr mod (by omega) hi
private theorem part113228to115532 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 905825≤d) (hi : d<924257) : ExcludesThrough 4096 d := by
  by_cases lt : d<915041
  · exact part113228to114380 pr mod lo lt
  · exact part114380to115532 pr mod (by omega) hi
private theorem part110924to115532 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 887393≤d) (hi : d<924257) : ExcludesThrough 4096 d := by
  by_cases lt : d<905825
  · exact part110924to113228 pr mod lo lt
  · exact part113228to115532 pr mod (by omega) hi
private theorem part106316to115532 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 850529≤d) (hi : d<924257) : ExcludesThrough 4096 d := by
  by_cases lt : d<887393
  · exact part106316to110924 pr mod lo lt
  · exact part110924to115532 pr mod (by omega) hi
private theorem part115916to116684 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 927329≤d) (hi : d<933473) : ExcludesThrough 4096 d := by
  by_cases lt : d<930401
  · exact primeComp115916 pr mod lo lt
  · exact primeComp116300 pr mod (by omega) hi
private theorem part115532to116684 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 924257≤d) (hi : d<933473) : ExcludesThrough 4096 d := by
  by_cases lt : d<927329
  · exact primeComp115532 pr mod lo lt
  · exact part115916to116684 pr mod (by omega) hi
private theorem part117068to117836 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 936545≤d) (hi : d<942689) : ExcludesThrough 4096 d := by
  by_cases lt : d<939617
  · exact primeComp117068 pr mod lo lt
  · exact primeComp117452 pr mod (by omega) hi
private theorem part116684to117836 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 933473≤d) (hi : d<942689) : ExcludesThrough 4096 d := by
  by_cases lt : d<936545
  · exact primeComp116684 pr mod lo lt
  · exact part117068to117836 pr mod (by omega) hi
private theorem part115532to117836 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 924257≤d) (hi : d<942689) : ExcludesThrough 4096 d := by
  by_cases lt : d<933473
  · exact part115532to116684 pr mod lo lt
  · exact part116684to117836 pr mod (by omega) hi
private theorem part118220to118988 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 945761≤d) (hi : d<951905) : ExcludesThrough 4096 d := by
  by_cases lt : d<948833
  · exact primeComp118220 pr mod lo lt
  · exact primeComp118604 pr mod (by omega) hi
private theorem part117836to118988 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 942689≤d) (hi : d<951905) : ExcludesThrough 4096 d := by
  by_cases lt : d<945761
  · exact primeComp117836 pr mod lo lt
  · exact part118220to118988 pr mod (by omega) hi
private theorem part119372to120140 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 954977≤d) (hi : d<961121) : ExcludesThrough 4096 d := by
  by_cases lt : d<958049
  · exact primeComp119372 pr mod lo lt
  · exact primeComp119756 pr mod (by omega) hi
private theorem part118988to120140 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 951905≤d) (hi : d<961121) : ExcludesThrough 4096 d := by
  by_cases lt : d<954977
  · exact primeComp118988 pr mod lo lt
  · exact part119372to120140 pr mod (by omega) hi
private theorem part117836to120140 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 942689≤d) (hi : d<961121) : ExcludesThrough 4096 d := by
  by_cases lt : d<951905
  · exact part117836to118988 pr mod lo lt
  · exact part118988to120140 pr mod (by omega) hi
private theorem part115532to120140 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 924257≤d) (hi : d<961121) : ExcludesThrough 4096 d := by
  by_cases lt : d<942689
  · exact part115532to117836 pr mod lo lt
  · exact part117836to120140 pr mod (by omega) hi
private theorem part120524to121292 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 964193≤d) (hi : d<970337) : ExcludesThrough 4096 d := by
  by_cases lt : d<967265
  · exact primeComp120524 pr mod lo lt
  · exact primeComp120908 pr mod (by omega) hi
private theorem part120140to121292 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 961121≤d) (hi : d<970337) : ExcludesThrough 4096 d := by
  by_cases lt : d<964193
  · exact primeComp120140 pr mod lo lt
  · exact part120524to121292 pr mod (by omega) hi
private theorem part121676to122444 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 973409≤d) (hi : d<979553) : ExcludesThrough 4096 d := by
  by_cases lt : d<976481
  · exact primeComp121676 pr mod lo lt
  · exact primeComp122060 pr mod (by omega) hi
private theorem part121292to122444 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 970337≤d) (hi : d<979553) : ExcludesThrough 4096 d := by
  by_cases lt : d<973409
  · exact primeComp121292 pr mod lo lt
  · exact part121676to122444 pr mod (by omega) hi
private theorem part120140to122444 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 961121≤d) (hi : d<979553) : ExcludesThrough 4096 d := by
  by_cases lt : d<970337
  · exact part120140to121292 pr mod lo lt
  · exact part121292to122444 pr mod (by omega) hi
private theorem part122828to123596 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 982625≤d) (hi : d<988769) : ExcludesThrough 4096 d := by
  by_cases lt : d<985697
  · exact primeComp122828 pr mod lo lt
  · exact primeComp123212 pr mod (by omega) hi
private theorem part122444to123596 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 979553≤d) (hi : d<988769) : ExcludesThrough 4096 d := by
  by_cases lt : d<982625
  · exact primeComp122444 pr mod lo lt
  · exact part122828to123596 pr mod (by omega) hi
private theorem part123596to124364 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 988769≤d) (hi : d<994913) : ExcludesThrough 4096 d := by
  by_cases lt : d<991841
  · exact primeComp123596 pr mod lo lt
  · exact primeComp123980 pr mod (by omega) hi
private theorem part124364to125000 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 994913≤d) (hi : d<1000001) : ExcludesThrough 4096 d := by
  by_cases lt : d<997985
  · exact primeComp124364 pr mod lo lt
  · exact primeComp124748 pr mod (by omega) hi
private theorem part123596to125000 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 988769≤d) (hi : d<1000001) : ExcludesThrough 4096 d := by
  by_cases lt : d<994913
  · exact part123596to124364 pr mod lo lt
  · exact part124364to125000 pr mod (by omega) hi
private theorem part122444to125000 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 979553≤d) (hi : d<1000001) : ExcludesThrough 4096 d := by
  by_cases lt : d<988769
  · exact part122444to123596 pr mod lo lt
  · exact part123596to125000 pr mod (by omega) hi
private theorem part120140to125000 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 961121≤d) (hi : d<1000001) : ExcludesThrough 4096 d := by
  by_cases lt : d<979553
  · exact part120140to122444 pr mod lo lt
  · exact part122444to125000 pr mod (by omega) hi
private theorem part115532to125000 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 924257≤d) (hi : d<1000001) : ExcludesThrough 4096 d := by
  by_cases lt : d<961121
  · exact part115532to120140 pr mod lo lt
  · exact part120140to125000 pr mod (by omega) hi
private theorem part106316to125000 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 850529≤d) (hi : d<1000001) : ExcludesThrough 4096 d := by
  by_cases lt : d<924257
  · exact part106316to115532 pr mod lo lt
  · exact part115532to125000 pr mod (by omega) hi
theorem factors700001to1000001 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 700001≤d) (hi : d<1000001) : ExcludesThrough 4096 d := by
  by_cases lt : d<850529
  · exact part87500to106316 pr mod lo lt
  · exact part106316to125000 pr mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
