import Lorenz.Stream.Fast
import Lorenz.Stream.Parser

namespace Lorenz.Stream

def Func.formula (f : Func) : String :=
  if let some p := f.stepRates then Rates.render f.readers p else f.work.bill.render 1

def Func.widthFormula (f : Func) : String :=
  if let some p := f.widthRates then Rates.render f.readers p else f.output.bill.render 1

end Lorenz.Stream
