module
public import CliPrefix.Types
public import CliScan
public import CliWords
@[expose] public section

/-! Share the translated long names, one-dash exclusions and first
equals scan with the rest of the CLI. -/
namespace CliPrefix

def parsed_long_option := bald_args_spelling.parsed_long_option
def short_with_one_dash := bald_driver_options.bald_args_spelling.short_with_one_dash
def scan.before_equals := bald_driver_options.bald_args_spelling.scan.before_equals

end CliPrefix
