// Headless ETL analysis extension for PerfView 3.2.6.
// Build and usage: windows-cpu-stacks.md. Raw exports stay out of Git.
using System;
using System.Collections.Generic;
using System.Globalization;
using System.IO;
using System.Xml;
using PerfViewExtensibility;
using Microsoft.Diagnostics.Tracing.Etlx;
using Microsoft.Diagnostics.Tracing.Stacks;

public class Commands : CommandEnvironment
{
    public void Export(string file, string output)
    {
        using (var etl = OpenETLFile(file))
        {
            var process = etl.Processes.LastProcessWithName("bald");
            if (process == null)
                throw new InvalidOperationException("The trace contains no Bald process.");
            etl.SetFilterProcess(process);
            var stacks = etl.CPUStacks();
            stacks.LookupWarmSymbols(1);
            Write(stacks.StackSource, etl.TraceLog.EventsLost, output);
        }
    }

    /// The Bald processes of a trace, one per line: id, start and duration
    /// in milliseconds from the trace's start, and command line.
    public void ListProcesses(string file, string output)
    {
        using (var etl = OpenETLFile(file))
        using (var writer = new StreamWriter(output))
        {
            foreach (TraceProcess process in etl.TraceLog.Processes)
            {
                if (!string.Equals(process.Name, "bald", StringComparison.OrdinalIgnoreCase))
                    continue;
                writer.WriteLine(string.Format(CultureInfo.InvariantCulture, "{0} {1:F1} {2:F1} {3}",
                    process.ProcessID, process.StartTimeRelativeMsec,
                    process.EndTimeRelativeMsec - process.StartTimeRelativeMsec, process.CommandLine));
            }
        }
    }

    /// Thread-time stacks of the Bald process with this id: CPU samples and
    /// blocked time, each at the stack it was spent in. Needs a trace with
    /// context-switch and ready-thread stacks.
    public void ThreadTime(string file, string processId, string output)
    {
        using (var etl = OpenETLFile(file))
        {
            var id = int.Parse(processId, CultureInfo.InvariantCulture);
            TraceProcess process = null;
            foreach (TraceProcess candidate in etl.TraceLog.Processes)
            {
                if (candidate.ProcessID == id)
                    process = candidate;
            }
            if (process == null)
                throw new InvalidOperationException("The trace has no process " + processId + ".");
            etl.SetFilterProcess(process);
            var stacks = etl.ThreadTimeStacks();
            stacks.LookupWarmSymbols(1);
            Write(stacks.StackSource, etl.TraceLog.EventsLost, output);
        }
    }

    static void Write(StackSource source, int lost, string output)
    {
        using (var writer = XmlWriter.Create(output, new XmlWriterSettings { Indent = false }))
        {
            writer.WriteStartElement("Profile");
            writer.WriteAttributeString("LostEvents", lost.ToString());
            var seen = new HashSet<int>();
            var frames = new HashSet<int>();
            source.ForEach(delegate(StackSourceSample sample)
            {
                // Filtered sources have sparse indices. Only visit sampled chains.
                var index = sample.StackIndex;
                while ((int)index >= 0 && seen.Add((int)index))
                {
                    var frame = source.GetFrameIndex(index);
                    var caller = source.GetCallerIndex(index);
                    if (frames.Add((int)frame))
                    {
                        writer.WriteStartElement("F");
                        writer.WriteAttributeString("id", ((int)frame).ToString());
                        writer.WriteString(source.GetFrameName(frame, false));
                        writer.WriteEndElement();
                    }
                    writer.WriteStartElement("S");
                    writer.WriteAttributeString("id", ((int)index).ToString());
                    writer.WriteAttributeString("frame", ((int)frame).ToString());
                    writer.WriteAttributeString("caller", ((int)caller).ToString());
                    writer.WriteEndElement();
                    index = caller;
                }
                writer.WriteStartElement("P");
                writer.WriteAttributeString("stack", ((int)sample.StackIndex).ToString());
                writer.WriteAttributeString("time", sample.TimeRelativeMSec.ToString(CultureInfo.InvariantCulture));
                writer.WriteAttributeString("metric", sample.Metric.ToString(CultureInfo.InvariantCulture));
                writer.WriteEndElement();
            });
            writer.WriteEndElement();
        }
    }
}
