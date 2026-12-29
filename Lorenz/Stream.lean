import Lorenz.Stream.Sound
import Lorenz.Stream.Parser

namespace Lorenz.Stream

def Func.formula (f : Func) : String := f.work.bill.render 1

def Func.widthFormula (f : Func) : String := f.output.bill.render 1

end Lorenz.Stream
