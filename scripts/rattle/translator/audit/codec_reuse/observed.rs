// Model only the boundary at Session. The compressor receives the same
// authenticated payloads as the on-disk Rust replay. Keep both sets
// separate so a concurrent publisher cannot turn a cold miss into a hit.
use bald_par::Mutex;
use std::sync::Arc;

type Rows = Vec<([u8; 16], Arc<[u8]>)>;
pub enum PlanPhase { Compression }
pub struct Session {
    pub warm: bool,
    previous: Rows,
    current: Mutex<Vec<([u8; 16], Payload)>>,
}

impl Session {
    pub fn new(entries: Vec<crate::Entry>) -> Self {
        let mut previous = Vec::new();
        for (key, bytes) in entries {
            previous.push((key, Arc::from(bytes)));
        }
        Self { warm: !previous.is_empty(), previous, current: Mutex::default() }
    }
    pub fn probe_plan(&self, _: PlanPhase, key: [u8; 16]) -> Option<Arc<[u8]>> {
        self.retained(key)
    }
    pub fn retained(&self, key: [u8; 16]) -> Option<Arc<[u8]>> {
        self.previous.iter().find(|(id, _)| *id == key).map(|(_, bytes)| bytes.clone())
    }
    pub fn accept_plan(&self, _: PlanPhase, key: [u8; 16], bytes: Arc<[u8]>) {
        self.record_shared(key, bytes);
    }
    fn keep(&self, key: [u8; 16], payload: Payload) {
        self.current.with(|next| {
            if let Some((_, previous)) = next.iter().find(|(id, _)| *id == key) {
                assert!(previous.bytes() == payload.bytes());
            } else {
                next.push((key, payload));
            }
        });
    }
@RECORD@
    pub fn emit(&self, out: &mut Vec<u8>, ids: &[crate::Id]) {
        self.current.with(|next| {
            for (id, _) in next.iter() {
                assert!(ids.contains(id));
            }
            for &id in ids {
                out.extend_from_slice(&id);
                if let Some((_, data)) = next.iter().find(|(key, _)| *key == id) {
                    crate::blob(out, data.bytes());
                } else {
                    crate::blob(out, &[]);
                }
            }
        });
    }
}
