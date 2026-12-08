import CertifiedIndexMoment
namespace FourthKernel.Moments
open FourthKernel.Tail PrimeFourthUniversal PrimeFourthWindows PrimeFourthWide

theorem recover_pure_index {r b h E k s w p v z:ℕ} {ss:List Shape}
    (row:indexMoment r=(b+h)*(b+h-1)/2-((s+h)*ones (b-s) (answerWord ss k (b-s))+weightedPopulation E (b-s) (answerWord ss k (b-s))))
    (width:b-s=w) (pop:ones w (answerWord ss k w)=p)
    (weighted:weightedPopulation E w (answerWord ss k w)=v)
    (value:(b+h)*(b+h-1)/2-((s+h)*p+v)=z):indexMoment r=z:=by
  rw [width,pop,weighted] at row
  exact row.trans value

end FourthKernel.Moments

