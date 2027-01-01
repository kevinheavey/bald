// The image is owned by the caller until every section has been read.
// The outer driver admits ordinary copied images only.
struct ImagePolicy {
    relocatable: bool,
}

impl ImagePolicy {
    fn relocatable_output(&self) -> bool {
        self.relocatable
    }
}

enum ImageError {
    Bad(String),
    Unsupported(String),
}

type Result<T> = core::result::Result<T, ImageError>;

trait Context<T> {
    fn context(self, message: &'static str) -> Result<T>;
}

impl<T> Context<T> for Option<T> {
    fn context(self, message: &'static str) -> Result<T> {
        self.ok_or_else(|| ImageError::Bad(message.to_string()))
    }
}

macro_rules! anyhow {
    ($message:literal) => {
        ImageError::Bad(format!($message))
    };
}
macro_rules! bail {
    ($message:literal) => {
        return Err(anyhow!($message))
    };
}
macro_rules! ensure {
    ($condition:expr, $message:literal) => {
        if !$condition {
            bail!($message)
        }
    };
}

pub fn widen_object(
    par: &Par,
    file: &[u8],
    summary: bool,
    relocatable: bool,
) -> core::result::Result<Vec<u8>, crate::Reply> {
    let storage = ImagePolicy { relocatable };
    let result = if summary {
        widen::<true>(par, &storage, "member.o", file)
    } else {
        widen::<false>(par, &storage, "member.o", file)
    };
    result.map_err(|e| match e {
        ImageError::Bad(text) => crate::image_problem(7, text),
        ImageError::Unsupported(text) => crate::image_problem(8, text),
    })
}
