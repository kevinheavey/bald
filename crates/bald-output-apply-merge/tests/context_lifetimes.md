A cache cannot retain a job passed by value:
```compile_fail,E0515
use bald_input_types::ObjectFile;
use bald_output_apply_merge::{MergeLayout, MergeSlot, MergeState};
use bald_output_apply_types::Job;
fn escape<'a, 'link>(slot: &'a mut MergeSlot<'a, 'link, false>, job: Job, obj: &'a ObjectFile<'link>,
    layout: &'a MergeLayout<'a, 'link>) -> MergeState<'a, 'a, 'link, false> {
    slot.bind(&job, obj, layout)
}
```

Nor can it retain an object passed by value:
```compile_fail,E0515
use bald_input_types::ObjectFile;
use bald_output_apply_merge::{MergeLayout, MergeSlot, MergeState};
use bald_output_apply_types::Job;
fn escape<'a, 'link>(slot: &'a mut MergeSlot<'a, 'link, true>, job: &'a Job, obj: ObjectFile<'link>,
    layout: &'a MergeLayout<'a, 'link>) -> MergeState<'a, 'a, 'link, true> {
    slot.bind(job, &obj, layout)
}
```

A layout cannot be replaced while its cache is still in use:
```compile_fail,E0506
use bald_input_types::ObjectFile;
use bald_output_apply_merge::{MergeLayout, MergeSlot, MergeState};
use bald_output_apply_types::Job;
fn replace<'a, 'link>(job: &'a Job, obj: &'a ObjectFile<'link>,
    layout: &'a mut MergeLayout<'a, 'link>) {
    let mut slot = MergeSlot::<true>::empty();
    let cache = slot.bind(job, obj, layout);
    layout.merge = &[];
    drop(cache);
}
```

Resolving a cached symbol cannot substitute a second context:
```compile_fail,E0061
use bald_input_types::ObjectFile;
use bald_output_apply_merge::{MergeLayout, MergeState};
use bald_output_apply_types::Job;
fn substitute<'a, 'link>(state: &mut MergeState<'_, 'a, 'link, true>, job: &'a Job,
    obj: &'a ObjectFile<'link>, other: &'a MergeLayout<'a, 'link>) {
    let _ = unsafe { state.resolve(job, obj, other, 0, 0) };
}
```
