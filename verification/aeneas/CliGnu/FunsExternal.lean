module
public import CliGnu.Types
public import CliPrefix.Funs
@[expose] public section

/-! Use the same extracted GNU names and abbreviation lookup for
validation and the arity scan. -/
namespace CliGnu

def exact_gnu_long_option := CliPrefix.exact_gnu_long_option
def gnu_required_option := CliPrefix.gnu_required_option
def scan.gnu_expansion := CliPrefix.scan.gnu_expansion
def short_with_one_dash := CliPrefix.short_with_one_dash
def scan.before_equals := CliPrefix.scan.before_equals

end CliGnu
